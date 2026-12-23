"""Collect all 48 frozen Experiment 56 prompts on Gemini Neon High via Antigravity CLI (`agy`).

Preserves `panel.py`, `analysis.py`, `collect.py`, `test_panel.py`, `manifest.json`, and the
historical 15-row web-chat `neon.jsonl` completely untouched. Writes resumable SHA-256-verified
receipts to `neon_agy.jsonl` with `$0.00` extra spend (included Google AI Ultra subscription).
"""

from __future__ import annotations

import concurrent.futures as cf
import datetime
import json
import os
import subprocess
import tempfile
import threading
import time
from pathlib import Path

from panel import HERE, SYSTEM, cases, digest, parse, render

OUT_PATH = HERE / "neon_agy.jsonl"
MODEL_SLUG = "gemini-4-neon-high"
LOCK = threading.Lock()
DROP_ENV = {
    "OPENAI_API_KEY",
    "ANTHROPIC_API_KEY",
    "GEMINI_API_KEY",
    "XAI_API_KEY",
    "CODEX_API_KEY",
    "OPENAI_BASE_URL",
}


def load_done() -> set[str]:
    done: set[str] = set()
    if not OUT_PATH.exists():
        return done
    for line in OUT_PATH.read_text().splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        if row.get("status") == "ok":
            done.add(row["case"])
    return done


def call_agy(prompt: str, timeout: int = 240) -> dict:
    full_prompt = f"{SYSTEM}\n\n{prompt}"
    env = {k: v for k, v in os.environ.items() if k not in DROP_ENV}
    cmd = [
        "agy",
        "--disable-slash-commands",
        "--sandbox",
        "--model",
        MODEL_SLUG,
        f"--print={full_prompt}",
    ]
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        try:
            proc = subprocess.run(
                cmd,
                env=env,
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return {"status": "timeout", "raw": "", "exit": -1, "seconds": round(time.time() - t0, 1)}
    return {
        "status": "ok" if proc.returncode == 0 and proc.stdout.strip() else "client_error",
        "raw": proc.stdout.strip(),
        "stderr_tail": proc.stderr.strip()[-200:],
        "exit": proc.returncode,
        "seconds": round(time.time() - t0, 1),
    }


def run_one(key: str, sha: str, agy_version: str) -> tuple[str, str]:
    prompt = render(key)
    if digest(prompt) != sha:
        raise ValueError(f"SHA mismatch for {key}")
    rec = None
    for attempt in range(1, 3):
        rec = call_agy(prompt)
        if rec["status"] == "ok":
            try:
                rating, expected = parse(rec["raw"])
                rec["parsed"] = [rating, expected]
            except (TypeError, ValueError, KeyError):
                rec["status"] = "malformed"
        row = {
            "case": key,
            "sha": sha,
            "system_sha256": digest(SYSTEM),
            "model": MODEL_SLUG,
            "effort": "high",
            "attempt": attempt,
            "client": "Antigravity CLI (agy --sandbox --disable-slash-commands)",
            "version": agy_version,
            "utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
            **rec,
        }
        with LOCK:
            with OUT_PATH.open("a") as fh:
                fh.write(json.dumps(row, ensure_ascii=False) + "\n")
        print(f"neon_agy {key} attempt={attempt} {row['status']} ({row['seconds']}s)", flush=True)
        if rec["status"] == "ok":
            return key, "ok"
        time.sleep(2 * attempt)
    assert rec is not None
    return key, rec["status"]


def main() -> None:
    agy_version = subprocess.check_output(["agy", "--version"], text=True).strip()
    plan = cases()
    done = load_done()
    todo = [(k, s) for k, s in plan.items() if k not in done]
    print(f"Exp 56 neon_agy: {len(done)}/48 done, {len(todo)} remaining (agy {agy_version})", flush=True)
    if not todo:
        return
    with cf.ThreadPoolExecutor(max_workers=3) as ex:
        futs = [ex.submit(run_one, k, s, agy_version) for k, s in todo]
        statuses = [f.result()[1] for f in futs]
    ok_now = len(load_done())
    print(f"Exp 56 neon_agy finished batch: {ok_now}/48 ok (batch ok={statuses.count('ok')}/{len(statuses)})", flush=True)


if __name__ == "__main__":
    main()
