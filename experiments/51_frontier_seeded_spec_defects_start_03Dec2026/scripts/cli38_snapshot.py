# 12-03-2026: unmodified Exp38 harness snapshot below; source sha256 b19eb1139e6988e669e4abb6b164c371262f961c3b6ea2301d968a33df7d47e4
#!/usr/bin/env python3
"""Experiment 38 (dated 12-02-2026): rerun the frozen H2 prompt on the 75 old outputs x 3 repeats in subscription CLIs.

Judges (PREREG.md section 3):
  astra : GPT-6 Astra, reasoning high, one-turn Codex CLI (read-only sandbox, empty cwd, no tools)
  opus  : Claude Opus 5.5, effort high, one-turn Claude Code (--tools "", empty cwd)

Routes, in the user's priority order (Vals and Stanford first, then personal):
  astra: vals-codex (CODEX_HOME ~/.codex-vals-skampere1), codex-su (~/.codex-su), codex-personal (~/.codex)
  opus : claude-vals, claude-stanford, claude-personal (the ~/.local/bin wrappers, which pin the plan grant)

OPENAI_API_KEY, ANTHROPIC_API_KEY, GEMINI_API_KEY and XAI_API_KEY are removed from the environment of every call.
Included plan usage only: the runner reads plan usage before the run and every --gate-every calls and stops once any
weekly window is >= 80% used, the plan reports credits, overage, or a rate-limit block.
Resumable by request id (<item>#r<1..3>): ids with status ok are skipped. Every attempt (ok, unparsable, error,
timeout, quota_stop) is appended to --out with raw response, route, model, effort, elapsed seconds.
Prompts never leave /tmp; the log keeps only the request id and the judge's response.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HOME = Path.home()
DROP_KEYS = ("OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GEMINI_API_KEY", "XAI_API_KEY",
             "CODEX_API_KEY", "OPENAI_BASE_URL", "ANTHROPIC_AUTH_TOKEN", "ANTHROPIC_BASE_URL")
CODEX_HOMES = {"vals-codex": HOME / ".codex-vals-skampere1", "codex-su": HOME / ".codex-su", "codex-personal": HOME / ".codex"}
CLAUDE_WRAPPERS = {"claude-vals": HOME / ".local/bin/claude-vals", "claude-stanford": HOME / ".local/bin/claude-stanford",
                   "claude-personal": HOME / ".local/bin/claude-personal"}
MODEL = {"astra": "gpt-6-astra", "opus": "claude-opus-5-5"}
EFFORT = "high"
SCORE_RE = re.compile(r'"final_score_0_5"\s*:\s*(\d+)')
LOCK = threading.Lock()
WEEKLY_STOP = 80.0


def clean_env() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if k not in DROP_KEYS}


def parse_h2(raw: str) -> tuple[int | None, str]:
    """Return (final_score_0_5, method). Strict JSON first; fall back to a single unambiguous regex hit (Exp 25 rule)."""
    i = raw.find("{")
    while i >= 0:
        try:
            obj, _ = json.JSONDecoder().raw_decode(raw[i:])
            if isinstance(obj, dict) and "final_score_0_5" in obj:
                v = obj["final_score_0_5"]
                if isinstance(v, bool):
                    return None, "json_bool_score"
                if isinstance(v, int) or (isinstance(v, str) and v.strip().isdigit()) or (isinstance(v, float) and v == int(v)):
                    s = int(v)
                    return (s, "json") if 0 <= s <= 5 else (None, "json_out_of_range")
                return None, "json_non_integer_score"
        except ValueError:
            pass
        i = raw.find("{", i + 1)
    hits = set(SCORE_RE.findall(raw))
    if len(hits) == 1:
        s = int(hits.pop())
        return (s, "regex") if 0 <= s <= 5 else (None, "regex_out_of_range")
    return None, "unparsable"


# ---------------------------------------------------------------- quota gates
def codex_usage(route: str) -> dict:
    r = subprocess.run([sys.executable, str(HOME / ".local/bin/codex-usage.py"), "--home", str(CODEX_HOMES[route])],
                       capture_output=True, text=True, timeout=60, env=clean_env())
    return json.loads(r.stdout.strip().splitlines()[-1])


def codex_gate(route: str) -> tuple[bool, dict]:
    u = codex_usage(route)
    ok = u.get("ordinaryUsageAllowed", True) and not u.get("rateLimitReachedType")
    cr = u.get("credits") or {}
    if cr.get("hasCredits") or cr.get("unlimited"):
        ok = False
    weekly = [u[w] for w in ("primary", "secondary") if u.get(w)]
    if not any(w.get("windowDurationMins") == 10080 for w in weekly):
        ok = False
    for w in weekly:
        if w["usedPercent"] >= WEEKLY_STOP:
            ok = False
    return ok, u


class ClaudeGate:
    """Reads rate_limit_event lines that Claude Code emits in stream-json mode; blocks at >= 80% weekly or overage use."""

    def __init__(self) -> None:
        self.last: dict = {}
        self.blocked = ""

    def update(self, ev: dict) -> None:
        info = ev.get("rate_limit_info") or {}
        kind = info.get("rateLimitType") or "unknown"
        self.last[kind] = info
        util = info.get("utilization")
        if info.get("isUsingOverage"):
            self.blocked = f"overage in use ({kind})"
        if info.get("status") not in (None, "allowed", "allowed_warning"):
            self.blocked = f"status {info.get('status')} ({kind})"
        if isinstance(util, (int, float)) and kind.startswith("seven_day"):
            pct = util * 100 if util <= 1 else util
            if pct >= WEEKLY_STOP:
                self.blocked = f"{kind} utilization {pct:.0f}% >= {WEEKLY_STOP:.0f}%"


# ---------------------------------------------------------------- calls
def call_astra(route: str, prompt: str, timeout: int) -> dict:
    env = clean_env()
    env["CODEX_HOME"] = str(CODEX_HOMES[route])
    cmd = ["codex", "--ask-for-approval", "never", "exec", "--json", "--skip-git-repo-check", "--sandbox", "read-only",
           "--model", MODEL["astra"], "--ignore-user-config", "-c", "forced_login_method=chatgpt",
           "-c", f'model_reasoning_effort="{EFFORT}"', "-"]
    with tempfile.TemporaryDirectory(prefix="exp38_empty_") as empty:
        r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=empty, env=env, timeout=timeout)
    text, usage, n_tool = "", None, 0
    for line in r.stdout.splitlines():
        try:
            ev = json.loads(line)
        except ValueError:
            continue
        if ev.get("type") == "item.completed":
            it = ev.get("item", {})
            if it.get("type") == "agent_message":
                text = it.get("text", "")
            elif it.get("type") not in ("reasoning",):
                n_tool += 1
        elif ev.get("type") == "turn.completed":
            usage = ev.get("usage")
    return {"returncode": r.returncode, "text": text, "usage": usage, "non_message_items": n_tool,
            "stderr_tail": r.stderr[-300:] if r.returncode else ""}


def call_opus(route: str, prompt: str, timeout: int, gate: ClaudeGate) -> dict:
    cmd = [str(CLAUDE_WRAPPERS[route]), "-p", "--model", MODEL["opus"], "--effort", EFFORT, "--tools", "",
           "--dangerously-skip-permissions", "--output-format", "stream-json", "--verbose"]
    with tempfile.TemporaryDirectory(prefix="exp38_empty_") as empty:
        r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=empty, env=clean_env(), timeout=timeout)
    text, usage, model_seen, n_tool, is_error = "", None, None, 0, False
    for line in r.stdout.splitlines():
        try:
            ev = json.loads(line)
        except ValueError:
            continue
        t = ev.get("type")
        if t == "rate_limit_event":
            with LOCK:
                gate.update(ev)
        elif t == "assistant":
            msg = ev.get("message", {})
            model_seen = msg.get("model", model_seen)
            n_tool += sum(1 for c in msg.get("content", []) if c.get("type") == "tool_use")
        elif t == "result":
            text = ev.get("result") or ""
            usage = {"usage": ev.get("usage"), "total_cost_usd_list_price": ev.get("total_cost_usd"),
                     "modelUsage": list((ev.get("modelUsage") or {}).keys())}
            is_error = bool(ev.get("is_error"))
    return {"returncode": r.returncode if not is_error else (r.returncode or 1), "text": text, "usage": usage,
            "model_reported": model_seen, "non_message_items": n_tool, "stderr_tail": r.stderr[-300:] if r.returncode else ""}


def append(out: Path, rec: dict) -> None:
    with LOCK:
        with out.open("a", encoding="utf-8") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def one(judge: str, route: str, row: dict, req_sha: str, out: Path, timeout: int, retries: int, gate: ClaudeGate) -> dict:
    prompt = row["system"] + "\n\n" + row["user"]
    for attempt in range(1, retries + 2):
        t0 = time.time()
        base = {"id": row["id"], "item": row["item"], "task": row["task"], "repeat": row["repeat"], "judge": judge,
                "route": route, "model": MODEL[judge], "effort": EFFORT,
                "harness": "codex_cli_exec_one_turn" if judge == "astra" else "claude_code_print_one_turn",
                "attempt": attempt, "requests_sha256": req_sha,
                "started_utc": dt.datetime.now(dt.timezone.utc).isoformat()}
        try:
            res = call_astra(route, prompt, timeout) if judge == "astra" else call_opus(route, prompt, timeout, gate)
            score, method = parse_h2(res["text"]) if res["text"] else (None, "empty")
            status = "ok" if (res["returncode"] == 0 and score is not None) else ("error" if res["returncode"] else "unparsable")
            rec = dict(base, status=status, final_score_0_5=score, parse_method=method, raw_response=res["text"],
                       usage=res["usage"], model_reported=res.get("model_reported"), non_message_items=res["non_message_items"],
                       returncode=res["returncode"], stderr_tail=res["stderr_tail"], elapsed_seconds=round(time.time() - t0, 2))
        except subprocess.TimeoutExpired:
            rec = dict(base, status="timeout", final_score_0_5=None, raw_response="", elapsed_seconds=round(time.time() - t0, 2))
        except Exception as exc:  # noqa: BLE001
            rec = dict(base, status="error", final_score_0_5=None, raw_response="", error=str(exc)[:300],
                       elapsed_seconds=round(time.time() - t0, 2))
        append(out, rec)
        if rec["status"] == "ok":
            return rec
        if gate.blocked:
            return rec
        time.sleep(5 * attempt)
    return rec


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--judge", required=True, choices=["astra", "opus"])
    ap.add_argument("--route", required=True, choices=list(CODEX_HOMES) + list(CLAUDE_WRAPPERS))
    ap.add_argument("--requests", default="/tmp/requests_h2_old75_r3.jsonl")
    ap.add_argument("--out", required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--retries", type=int, default=2)
    ap.add_argument("--limit", type=int, default=0, help="smoke test: only the first N pending ids")
    ap.add_argument("--gate-every", type=int, default=20)
    a = ap.parse_args()
    if (a.judge == "astra") != (a.route in CODEX_HOMES):
        raise SystemExit("route does not match judge")
    req = Path(a.requests)
    req_sha = hashlib.sha256(req.read_bytes()).hexdigest()
    rows = [json.loads(l) for l in req.read_text().splitlines() if l.strip()]
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = set()
    if out.exists():
        done = {json.loads(l)["id"] for l in out.read_text().splitlines() if l.strip() and json.loads(l).get("status") == "ok"}
    todo = [r for r in rows if r["id"] not in done]
    if a.limit:
        todo = todo[: a.limit]
    print(f"[{a.judge}/{a.route}] requests={len(rows)} sha256={req_sha} ok_already={len(done)} todo={len(todo)}", flush=True)
    if not todo:
        return

    lockf = None
    if a.route == "vals-codex":  # the Vals Codex profile runs one job at a time (shared with ~/.local/bin/vals-codex)
        folder = HOME / ".local/state/plan-router"
        lockf = (folder / "vals-codex.lock").open("a")
        try:
            fcntl.flock(lockf, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Vals Codex profile already in use by another job")

    gate = ClaudeGate()

    def check_gate() -> bool:
        if a.judge == "astra":
            ok, u = codex_gate(a.route)
            append(out, {"id": "__quota__", "status": "quota_read", "route": a.route, "ok": ok, "usage": u,
                         "observed_utc": dt.datetime.now(dt.timezone.utc).isoformat()})
            print(f"[gate] {a.route} ok={ok} " + json.dumps({k: u.get(k) for k in ('primary', 'secondary', 'credits')}), flush=True)
            return ok
        if gate.last:
            append(out, {"id": "__quota__", "status": "quota_read", "route": a.route, "ok": not gate.blocked,
                         "usage": gate.last, "observed_utc": dt.datetime.now(dt.timezone.utc).isoformat()})
            print(f"[gate] {a.route} blocked={gate.blocked!r} " + json.dumps(gate.last)[:400], flush=True)
        return not gate.blocked

    if not check_gate():
        raise SystemExit("quota gate failed before start")
    n_ok = n_bad = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as ex:
        pending = list(todo)
        futs = set()
        n_sub = 0
        stop = False
        while pending or futs:
            while pending and len(futs) < a.workers and not stop:
                futs.add(ex.submit(one, a.judge, a.route, pending.pop(0), req_sha, out, a.timeout, a.retries, gate))
                n_sub += 1
                if n_sub % a.gate_every == 0 and not check_gate():
                    stop = True
            if not futs:
                break
            fin, futs = concurrent.futures.wait(futs, return_when=concurrent.futures.FIRST_COMPLETED)
            for f in fin:
                rec = f.result()
                if rec["status"] == "ok":
                    n_ok += 1
                else:
                    n_bad += 1
                    print(f"[{a.judge}] NOT OK id={rec['id']} status={rec['status']} {rec.get('error') or rec.get('stderr_tail') or rec.get('raw_response', '')[:150]}", flush=True)
                if (n_ok + n_bad) % 10 == 0:
                    print(f"[{a.judge}] progress ok={n_ok} not_ok={n_bad} last={rec['id']} score={rec.get('final_score_0_5')} {rec['elapsed_seconds']}s", flush=True)
            if gate.blocked and not stop:
                print(f"[gate] stopping: {gate.blocked}", flush=True)
                stop = True
            if stop:
                pending = []
    check_gate()
    print(f"[{a.judge}/{a.route}] FINISHED ok={n_ok} not_ok={n_bad} stopped_by_gate={stop}", flush=True)


if __name__ == "__main__":
    main()
