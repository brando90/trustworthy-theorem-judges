"""Collect serial replies on one included client. Never retry a returned score."""

import datetime
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from panel import HERE, MODELS, SYSTEM, cases, digest, load, parse, pilot, render


def opus(prompt):
    env = {
        k: os.environ[k] for k in ("PATH", "HOME", "USER", "TMPDIR") if k in os.environ
    }
    cmd = [
        "claude",
        "-p",
        "--model",
        MODELS["opus"],
        "--effort",
        "high",
        "--system-prompt",
        SYSTEM,
        "--tools",
        "",
        "--setting-sources",
        "",
        "--no-session-persistence",
        "--disable-slash-commands",
        "--mcp-config",
        '{"mcpServers":{}}',
        "--strict-mcp-config",
        "--output-format",
        "stream-json",
        "--verbose",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        try:
            proc = subprocess.run(
                cmd,
                env=env,
                cwd=tmp,
                input=prompt,
                capture_output=True,
                text=True,
                check=False,
                timeout=180,
            )
        except subprocess.TimeoutExpired:
            return {"status": "timeout"}
    steps = []
    for line in proc.stdout.splitlines():
        try:
            steps.append(json.loads(line))
        except ValueError:
            return {"status": "malformed_client", "stdout_sha256": digest(proc.stdout)}
    init = next((e for e in steps if e.get("subtype") == "init"), {})
    last = next((e for e in reversed(steps) if e["type"] == "result"), {})
    limits = [e["rate_limit_info"] for e in steps if e["type"] == "rate_limit_event"]
    if not last.get("result") and not any(e["type"] == "assistant" for e in steps):
        raise RuntimeError("no model reply, check service before resuming")
    rec = {
        "raw": last.get("result", ""),
        "observed": list(last.get("modelUsage", {})),
        "tools": init.get("tools"),
        "turns": last.get("num_turns"),
        "exit": proc.returncode,
        "system_sha256": digest(SYSTEM),
        "version": init.get("claude_code_version"),
    }
    if (
        init.get("model") != MODELS["opus"]
        or init.get("tools") != []
        or rec["observed"] != [MODELS["opus"]]
        or rec["turns"] != 1
        or proc.returncode
        or last.get("is_error")
        or rec["version"] != "2.1.352"
    ):
        return dict(rec, status="client_or_pin_error")
    keep_running = bool(limits) and all(
        e.get("status") in ("allowed", "allowed_warning")
        and e.get("isUsingOverage") is False
        and e.get("overageStatus") == "rejected"
        and e.get("unifiedWindows", {}).get("seven_day", {}).get("utilization", 1) < 0.8
        for e in limits
    )
    return dict(rec, status="ok", stop=not keep_running)


def astra(prompt):
    subprocess.run(
        [
            sys.executable,
            Path.home() / "agents-config/tools/plan-router/codex-usage.py",
            "--home",
            os.environ["CODEX_HOME"],
            "--gate",
            "80",
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    if (
        subprocess.check_output(["codex", "--version"], text=True).strip()
        != "codex-cli 0.179.0"
    ):
        raise RuntimeError("Codex version changed")
    reply = pilot.judge(prompt)
    if reply["status"] == "client_or_pin_error" and not reply.get("raw"):
        raise RuntimeError("no reply from Codex")
    return dict(reply, version="0.179.0")


def record(model, key, sha, rec):
    if rec["status"] in {"ok", "malformed"}:
        try:
            parse(rec["raw"])
            rec["status"] = "ok"
        except (TypeError, ValueError, KeyError):
            rec["status"] = "malformed"
    row = dict(
        rec,
        case=key,
        sha=sha,
        model=MODELS[model],
        effort="high",
        utc=datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
    )
    with (HERE / (model + ".jsonl")).open("a") as out:
        out.write(json.dumps(row, ensure_ascii=False) + "\n")
    print(model, key, row["status"], flush=True)


def next_web():
    plan = cases()
    _, seen = load("neon", plan)
    return next((k for k in plan if k not in seen), None)


def save_web(key, raw, before, after, tools):
    if not key or key != next_web():
        raise ValueError("out-of-order or duplicate")
    status = (
        "ok"
        if before == after == "Neon High" and tools == []
        else "client_or_pin_error"
    )
    record(
        "neon",
        key,
        cases()[key],
        {
            "status": status,
            "raw": raw,
            "before": before,
            "after": after,
            "client": "Gemini web, new standard chat",
            "tools": tools,
        },
    )


def run(model):
    if model == "neon":
        key = next_web()
        if len(sys.argv) == 2:
            if key:
                print(key, file=sys.stderr)
                sys.stdout.write(render(key))
        else:
            save_web(
                sys.argv[2],
                sys.stdin.read(),
                sys.argv[3],
                sys.argv[4],
                json.loads(sys.argv[5]),
            )
        return
    judge = {"astra": astra, "opus": opus}[model]
    plan = cases()
    _, seen = load(model, plan)
    for key, sha in plan.items():
        if key in seen:
            continue
        prompt = render(key)
        if digest(prompt) != sha:
            raise ValueError(key)
        rec = judge(prompt)
        record(model, key, sha, rec)
        if rec.get("stop") or rec["status"] in {
            "tool_attempt",
            "client_or_pin_error",
            "malformed_client",
        }:
            raise RuntimeError("check client and allowance before continuing")


if __name__ == "__main__":
    run(sys.argv[1])
