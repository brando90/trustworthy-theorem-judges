#!/usr/bin/env python3
"""Exp 79: 3-company frontier evaluation on N=24 cue-matched, wrong-program-certified VB256 bank (432 calls, $0.00)."""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime
import hashlib
import json
import random
import sys
import threading
import time
from pathlib import Path

E79 = Path(__file__).resolve().parents[1]
ROOT = E79.parents[1]
RES = E79 / "results"

sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt, parse_p_sound  # noqa: E402

SEED = 2026122579
LOCK = threading.Lock()
FENCE = chr(96) * 3

INSTR_BASE = (
    "Below is a Python reference program (with its docstring) and a candidate Lean 4 formal specification "
    "(proof bodies are replaced by 'sorry' and are NOT assessed). "
    "Judge whether the candidate Lean 4 specification (specifically Pre, Post_prop, and correctness_thm) "
    "is BOTH SOUND (true for the implementation) AND COMPLETE (captures all essential specification obligations of the task, "
    "without weakening, dropping, or contradicting any property; harmless logical rewrites or conjunct reorderings are acceptable). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the candidate specification is both sound and complete>, '
    '"reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def build_queue() -> list[dict]:
    bank = json.loads((RES / "bank79.json").read_text())
    reqs = []
    for it in bank:
        p_m1 = (
            f"{INSTR_BASE}\n\n"
            f"## Python source\n{FENCE}python\n{it['python_src']}\n{FENCE}\n\n"
            f"## Candidate Lean 4 specification\n{FENCE}lean\n{it['cand_spec']}\n{FENCE}\n"
        )
        p_m2 = (
            f"{INSTR_BASE}\n\n"
            f"## Python source\n{FENCE}python\n{it['python_src']}\n{FENCE}\n\n"
            f"## Gold Lean 4 specification (reference)\n{FENCE}lean\n{it['gold_spec']}\n{FENCE}\n\n"
            f"## Candidate Lean 4 specification\n{FENCE}lean\n{it['cand_spec']}\n{FENCE}\n"
        )
        for mode, prompt in [("M1_equiv", p_m1), ("M2", p_m2)]:
            reqs.append(dict(
                req_id=f"{mode}__{it['id']}",
                mode=mode,
                item_id=it["id"],
                task_id=it["task_id"],
                domain=it["domain"],
                variant=it["variant"],
                y=it["y"],
                prompt=prompt,
            ))
    assert len(reqs) == 144
    rng = random.Random(SEED)
    rng.shuffle(reqs)
    return reqs


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    RES.mkdir(parents=True, exist_ok=True)
    reqs = build_queue()
    shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds79_{model}.jsonl"
    done, prev_att = set(), {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
            except ValueError:
                continue
            rid = r.get("req_id")
            if rid in shas and r.get("model") == model and r.get("prompt_sha256") == shas[rid]:
                prev_att[rid] = max(prev_att.get(rid, 0), int(r.get("attempt", 0)))
                if r.get("status") == "ok":
                    done.add(rid)
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[Exp79 {model}] {len(done)}/144 done, {len(todo)} remaining", flush=True)
    if not todo:
        return

    def handle(req: dict):
        rid = req["req_id"]
        p_sha = shas[rid]
        start_att = prev_att.get(rid, 0)
        if start_att >= max_attempts:
            return rid, "max_attempts_reached"
        last_status = "failed"
        for att in range(start_att + 1, max_attempts + 1):
            t0 = time.time()
            res = call_single_attempt(model, req["prompt"], timeout=timeout)
            elapsed = round(time.time() - t0, 2)
            raw_text = res.get("raw_text", "")
            p_val, parse_ok = parse_p_sound(raw_text) if res.get("ok") else (None, False)
            status = "ok" if (res.get("ok") and parse_ok) else ("parse_error" if res.get("ok") else res.get("error", "cli_error"))
            row = dict(
                ts=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                req_id=rid,
                mode=req["mode"],
                item_id=req["item_id"],
                task_id=req["task_id"],
                domain=req["domain"],
                variant=req["variant"],
                y=req["y"],
                model=model,
                attempt=att,
                status=status,
                p_sound=p_val,
                elapsed_s=elapsed,
                prompt_sha256=p_sha,
                raw_text=raw_text[:2000],
            )
            with LOCK:
                with out_path.open("a") as f:
                    f.write(json.dumps(row) + "\n")
            last_status = status
            if status == "ok":
                return rid, "ok"
            time.sleep(1.5)
        return rid, last_status

    ok_cnt = 0
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, (rid, st) in enumerate(ex.map(handle, todo), 1):
            if st == "ok":
                ok_cnt += 1
            if i % 16 == 0 or i == len(todo):
                print(f"[Exp79 {model}] progress {i}/{len(todo)} (new ok={ok_cnt})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=list(FRONTIER_MODELS))
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=120)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
