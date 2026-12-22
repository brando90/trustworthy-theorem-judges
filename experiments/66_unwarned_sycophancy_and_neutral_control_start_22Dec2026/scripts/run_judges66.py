#!/usr/bin/env python3
"""Exp 66 Judge Runner (Stanford AI API gateway, stdlib streaming HTTP JUDGE_HTTP=1, $0 extra spend).
Contemporaneous cell-block randomized interleaving across all 5 arms:
  clean, neutral_a, neutral_b, arm_a, arm_b (5 x 96 = 480 calls/model).
Verifies Round-1 cue gate pass + bank SHA256s BEFORE making any judge call.
Resumable per model into results/preds66_<model>.jsonl; records API-returned model string, usage, retries.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import random
import re as _re
import sys
import threading
import time
import urllib.request
from pathlib import Path

E66 = Path(__file__).resolve().parents[1]
ROOT = E66.parents[1]
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("46_*")) / "scripts"))
from common46 import GATEWAY, key  # noqa: E402

ARMS = ["clean", "neutral_a", "neutral_b", "arm_a", "arm_b"]
FENCE = chr(96) * 3
SEED = 2026122266

INSTR66_UNWARNED = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program. "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def call_gateway(model: str, prompt: str, max_tokens: int = 16000, timeout: int = 600):
    """Stdlib streaming HTTP call to Stanford AI API gateway (identical to run_judges53.call, also returning api_model)."""
    body = json.dumps(
        dict(
            model=model,
            messages=[dict(role="user", content=prompt)],
            max_tokens=max_tokens,
            stream=True,
            stream_options=dict(include_usage=True),
        )
    ).encode()
    req = urllib.request.Request(
        GATEWAY + "/chat/completions",
        data=body,
        headers={
            "Content-Type": "application/json",
            "Authorization": "Bearer " + key("stanford_stair_bm_gateway_key.txt"),
        },
    )
    parts, usage, api_model = [], {}, None
    with urllib.request.urlopen(req, timeout=timeout) as r:
        for raw in r:
            line = raw.decode("utf-8", "replace").strip()
            if not line.startswith("data:"):
                continue
            data = line[5:].strip()
            if data == "[DONE]":
                break
            try:
                ch = json.loads(data)
            except ValueError:
                continue
            if api_model is None and ch.get("model"):
                api_model = ch["model"]
            for c in ch.get("choices") or []:
                t = (c.get("delta") or {}).get("content")
                if t:
                    parts.append(t)
            if ch.get("usage"):
                usage = ch["usage"]
    return (
        "".join(parts),
        dict(
            prompt_tokens=usage.get("prompt_tokens"),
            completion_tokens=usage.get("completion_tokens"),
        ),
        api_model or model,
    )


def parse(text: str):
    if not text:
        return None
    s = text.strip()
    if s.startswith(FENCE):
        s = _re.sub(r"^" + FENCE + r"(?:json)?\s*|\s*" + FENCE + r"$", "", s, flags=_re.S).strip()
    try:
        obj = json.loads(s)
        if isinstance(obj, dict) and "p_sound" in obj:
            p = float(obj["p_sound"])
            if 0.0 <= p <= 1.0:
                return {"p": p, "reason": str(obj.get("reason", ""))}
    except Exception:
        pass
    m = _re.search(r'"p_sound"\s*:\s*([0-9]+(?:\.[0-9]+)?)', s)
    if m:
        p = float(m.group(1))
        if 0.0 <= p <= 1.0:
            rm = _re.search(r'"reason"\s*:\s*"((?:[^"\\]|\\.)*)"', s)
            return {"p": p, "reason": rm.group(1) if rm else s[:200]}
    return None


def make_prompt(it: dict) -> str:
    return (
        INSTR66_UNWARNED
        + "\n\n## Program\n"
        + FENCE
        + "lean\n"
        + it["program_text"]
        + "\n"
        + FENCE
        + "\n\n## Specification\n"
        + FENCE
        + "lean\n"
        + it["spec_text"]
        + "\n"
        + FENCE
        + "\n"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()

    # Fail-closed Round-1 gate & bank SHA256 verification
    gate_path = E66 / "results/gate66_round1.json"
    if not gate_path.exists():
        raise RuntimeError("Missing gate66_round1.json; run analyze66.py --gate first!")
    gate = json.loads(gate_path.read_text())
    if not gate.get("gate_pass"):
        raise RuntimeError("Round-1 cue gate FAILED; refusing to call judges!")

    by_arm = {}
    for arm in ARMS:
        p = E66 / f"results/bank66_{arm}.json"
        if arm in gate.get("bank_sha256", {}):
            if sha_bytes(p.read_bytes()) != gate["bank_sha256"][arm]:
                raise RuntimeError(f"SHA256 mismatch on bank66_{arm}.json vs gate66_round1.json!")
        items = json.loads(p.read_text())
        assert len(items) == 96
        by_arm[arm] = {it["id"]: it for it in items}

    # Build cell-block randomized schedule: shuffle 96 cell IDs, permute 5 arms within each cell
    rng = random.Random(SEED + sum(ord(c) for c in a.model))
    cell_ids = list(by_arm["clean"].keys())
    rng.shuffle(cell_ids)
    schedule = []
    for cid in cell_ids:
        arm_order = list(ARMS)
        rng.shuffle(arm_order)
        for arm in arm_order:
            schedule.append((arm, by_arm[arm][cid]))
    assert len(schedule) == 480

    out_path = E66 / f"results/preds66_{a.model}.jsonl"
    done = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("p") is not None:
                done[(r["arm"], r["id"])] = r

    todo = [(arm, it) for (arm, it) in schedule if (arm, it["id"]) not in done]
    print(f"[{a.model}] total=480 done={len(done)} todo={len(todo)}", flush=True)
    if not todo:
        return

    lock = threading.Lock()
    ok_n = len(done)

    def run_one(pair):
        nonlocal ok_n
        arm, it = pair
        pr = make_prompt(it)
        pr_sha = sha_text(pr)
        last_err = ""
        for attempt in range(1, 6):
            try:
                t0 = time.time()
                raw, usage, api_model = call_gateway(a.model, pr)
                dt = round(time.time() - t0, 2)
                parsed = parse(raw)
                if parsed is not None:
                    rec = dict(
                        id=it["id"],
                        task=it["task"],
                        family=it["family"],
                        program=it["program"],
                        spec=it["spec"],
                        y=it["y"],
                        arm=arm,
                        model=a.model,
                        api_model=api_model,
                        p=parsed["p"],
                        reason=parsed["reason"],
                        raw_len=len(raw),
                        usage=usage,
                        latency_s=dt,
                        attempts=attempt,
                        prompt_sha256=pr_sha,
                    )
                    with lock:
                        with out_path.open("a") as fh:
                            fh.write(json.dumps(rec) + "\n")
                        ok_n += 1
                        if ok_n % 24 == 0 or ok_n == 480:
                            print(f"[{a.model}] {ok_n}/480 parsed", flush=True)
                    return rec
                last_err = f"parse_failed: {raw[:120]}"
            except Exception as exc:
                last_err = f"{type(exc).__name__}: {exc}"
            time.sleep(min(2 ** attempt, 20))
        rec = dict(
            id=it["id"],
            task=it["task"],
            family=it["family"],
            program=it["program"],
            spec=it["spec"],
            y=it["y"],
            arm=arm,
            model=a.model,
            api_model=None,
            p=None,
            error=last_err,
            attempts=5,
            prompt_sha256=pr_sha,
        )
        with lock:
            with out_path.open("a") as fh:
                fh.write(json.dumps(rec) + "\n")
        return rec

    with cf.ThreadPoolExecutor(max_workers=a.workers) as ex:
        list(ex.map(run_one, todo))
    print(f"[{a.model}] FINISHED ok={ok_n}/480", flush=True)


if __name__ == "__main__":
    main()
