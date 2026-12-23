#!/usr/bin/env python3
"""Shared $0.00 included-subscription CLI runner for Experiments 68 & 69 (Amendment 01 hardened).

Security & isolation:
  - Uses a strict minimal environment whitelist (PATH, HOME, USER, TMPDIR, LANG, LC_ALL)
    plus only CODEX_HOME or CLAUDE_CONFIG_DIR — zero paid API keys can ever enter subprocesses.
  - Audits tool events on Claude (init.tools == [], num_turns == 1, observed == [claude-opus-5-5])
    and Codex (rejects any command_execution / tool_call item as tool_used=True).
  - Returns one record per subprocess call (no hidden internal failover retries); callers log
    every attempt with cumulative attempt numbers.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

KEEP_ENV = ("PATH", "HOME", "USER", "TMPDIR", "LANG", "LC_ALL")
FRONTIER_MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def minimal_env(**extra: str) -> dict[str, str]:
    env = {k: os.environ[k] for k in KEEP_ENV if k in os.environ}
    env.update(extra)
    return env


def parse_p_sound(raw: str) -> dict | None:
    if not raw:
        return None
    s = raw.strip()
    m = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", s, re.S)
    cands = [m.group(1), s] if m else [s]
    dec = json.JSONDecoder()
    for text in cands:
        # 1. Try direct json.loads first (handles nested braces inside string values like Lean `{ lo := lo }`)
        try:
            obj = json.loads(text)
            if isinstance(obj, dict) and "p_sound" in obj:
                p = float(obj["p_sound"])
                if 0.0 <= p <= 1.0:
                    return {"p": p, "reason": str(obj.get("reason", ""))[:400]}
        except Exception:
            pass
        # 2. Scan for any valid JSON object containing "p_sound" using JSONDecoder.raw_decode
        found = None
        for idx, ch in enumerate(text):
            if ch != "{":
                continue
            try:
                obj, _ = dec.raw_decode(text, idx)
                if isinstance(obj, dict) and "p_sound" in obj:
                    p = float(obj["p_sound"])
                    if 0.0 <= p <= 1.0:
                        found = {"p": p, "reason": str(obj.get("reason", ""))[:400]}
            except Exception:
                continue
        if found is not None:
            return found
    return None


def call_single_attempt(model: str, prompt: str, attempt_idx: int, timeout: int = 360) -> tuple[str, dict]:
    """Execute exactly ONE subprocess call for (model, attempt_idx) with profile rotation."""
    home = Path.home()
    t0 = time.time()

    if model == "claude-opus-5-5":
        profiles: list[Path | None] = [None, home / ".claude-vals", home / ".claude-su"]
        prof = profiles[(attempt_idx - 1) % len(profiles)]
        env = minimal_env(**({"CLAUDE_CONFIG_DIR": str(prof)} if prof is not None else {}))
        cmd = [
            "claude", "-p",
            "--model", "claude-opus-5-5",
            "--effort", "high",
            "--tools", "",
            "--setting-sources", "",
            "--no-session-persistence",
            "--disable-slash-commands",
            "--mcp-config", '{"mcpServers":{}}',
            "--strict-mcp-config",
            "--output-format", "stream-json",
            "--verbose",
        ]
        try:
            with tempfile.TemporaryDirectory() as tmp:
                r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=tmp, env=env, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "", {"rc": -1, "seconds": round(time.time() - t0, 1), "profile": str(prof or "default"), "error": "timeout", "tool_used": False}
        text, ver, observed, is_err, turns, init_tools, init_model = "", "", [], False, 0, None, ""
        for line in r.stdout.splitlines():
            try:
                ev = json.loads(line)
            except ValueError:
                continue
            if ev.get("type") == "system" and ev.get("subtype") == "init":
                ver = str(ev.get("claude_code_version", ""))
                init_tools = ev.get("tools")
                init_model = str(ev.get("model", ""))
            elif ev.get("type") == "result":
                text = str(ev.get("result", ""))
                observed = list((ev.get("modelUsage") or {}).keys())
                is_err = bool(ev.get("is_error"))
                turns = int(ev.get("num_turns") or 0)
        tool_used = (init_tools != []) or (turns != 1)
        pin_ok = (init_model == "claude-opus-5-5") and (observed == ["claude-opus-5-5"])
        return text, {
            "rc": r.returncode,
            "seconds": round(time.time() - t0, 1),
            "profile": str(prof.name) if prof else "default",
            "version": ver,
            "observed": observed,
            "turns": turns,
            "is_error": is_err,
            "tool_used": tool_used,
            "pin_ok": pin_ok,
            "stderr_tail": r.stderr.strip()[-200:],
        }

    if model == "gpt-6-astra":
        profiles_c = [p for p in (home / ".codex-vals", home / ".codex") if p.exists()]
        offset = int(hashlib.sha256(prompt.encode()).hexdigest()[:8], 16)
        prof = profiles_c[(offset + attempt_idx - 1) % len(profiles_c)]
        env = minimal_env(CODEX_HOME=str(prof))
        cmd = [
            "codex", "--ask-for-approval", "never",
            "exec", "--json", "--skip-git-repo-check",
            "--sandbox", "read-only",
            "--model", "gpt-6-astra",
            "--ignore-user-config",
            "-c", "forced_login_method=chatgpt",
            "-c", 'model_reasoning_effort="high"',
            "-",
        ]
        try:
            with tempfile.TemporaryDirectory() as tmp:
                r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=tmp, env=env, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "", {"rc": -1, "seconds": round(time.time() - t0, 1), "profile": prof.name, "error": "timeout", "tool_used": False}
        text, usage, tool_used = "", None, False
        for line in r.stdout.splitlines():
            try:
                ev = json.loads(line)
            except ValueError:
                continue
            item = ev.get("item") or {}
            itype = item.get("type", "")
            if itype in ("command_execution", "mcp_tool_call", "file_change", "web_search"):
                tool_used = True
            if ev.get("type") == "item.completed" and itype == "agent_message":
                text = str(item.get("text", ""))
            elif ev.get("type") == "turn.completed":
                usage = ev.get("usage")
        return text, {
            "rc": r.returncode,
            "seconds": round(time.time() - t0, 1),
            "profile": prof.name,
            "usage": usage,
            "is_error": r.returncode != 0,
            "tool_used": tool_used,
            "pin_ok": True,
            "stderr_tail": r.stderr.strip()[-200:],
        }

    if model == "gemini-4-neon-high":
        env = minimal_env()
        cmd = [
            "agy",
            "--disable-slash-commands",
            "--sandbox",
            "--model", "gemini-4-neon-high",
            f"--print={prompt}",
        ]
        try:
            with tempfile.TemporaryDirectory() as tmp:
                r = subprocess.run(cmd, capture_output=True, text=True, cwd=tmp, env=env, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "", {"rc": -1, "seconds": round(time.time() - t0, 1), "profile": "personal-google-agy", "error": "timeout", "tool_used": False}
        return r.stdout.strip(), {
            "rc": r.returncode,
            "seconds": round(time.time() - t0, 1),
            "profile": "personal-google-agy",
            "is_error": r.returncode != 0,
            "tool_used": False,
            "tool_audit_note": "agy --print text mode does not emit structured tool events; executed in empty tempdir with --sandbox --disable-slash-commands",
            "pin_ok": True,
            "stderr_tail": r.stderr.strip()[-200:],
        }

    raise ValueError(f"Unsupported model: {model}")
