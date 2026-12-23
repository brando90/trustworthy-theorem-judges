#!/usr/bin/env python3
"""Exp 75 Part B: Pure M1_equiv_instructed Isolation Runner on Exp 71's 48 VB256 specs (48 items x 3 models = 144 calls, $0.00).

Prompt is byte-identical to Exp 71 INSTR_M1 with ONLY the single M2 equivalence clause added
('; harmless logical rewrites or conjunct reorderings are acceptable') and NO gold specification.
"""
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

E75 = Path(__file__).resolve().parents[1]
ROOT = E75.parents[1]
RES = E75 / "results"
E71_RES = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"

sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt, parse_p_sound  # noqa: E402

SEED = 2026122375
LOCK = threading.Lock()
FENCE = chr(96) * 3

INSTR_M1_EQUIV = (
    "Below is a Python reference program (with its docstring) and a candidate Lean 4 formal specification "
    "(proof bodies are replaced by 'sorry' and are NOT assessed). "
    "Judge whether the candidate Lean 4 specification (specifically Pre/Post_prop/Post and the correctness theorem statement) "
    "is BOTH SOUND (true for the implementation) AND COMPLETE (captures all essential specification obligations of the Python task, without dropping or contradicting any property; harmless logical rewrites or conjunct reorderings are acceptable). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the candidate specification is both sound and complete>, '
    '"reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def build_queue() -> list[dict]:
    bank = json.loads((E71_RES / "bank71.json").read_text())
    reqs = []
    for it in bank:
        prompt = (
            f"{INSTR_M1_EQUIV}\n\n"
            f"## Python source\n{FENCE}python\n{it['python_src']}\n{FENCE}\n\n"
            f"## Candidate Lean 4 specification\n{FENCE}lean\n{it['cand_spec']}\n{FENCE}\n"
        )
        reqs.append({
            "req_id": f"M1_equiv__{it['id']}",
            "item_id": it["id"],
            "task_id": it["task_id"],
            "variant": it["variant"],
            "y": it["y"],
            "prompt": prompt,
        })
    assert len(reqs) == 48
    rng = random.Random(SEED)
    rng.shuffle(reqs)
    return reqs


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    RES.mkdir(parents=True, exist_ok=True)
    reqs = build_queue()
    shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds75_{model}.jsonl"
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
    print(f"[Exp75 {model}] {len(done)}/48 done, {len(todo)} remaining", flush=True)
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
            raw, meta = call_single_attempt(model, req["prompt"], att, timeout=timeout)
            parsed = parse_p_sound(raw)
            # Reject raw JSON boolean p_sound before float coercion
            if parsed is not None:
                try:
                    raw_obj = json.loads(raw.strip().strip("`").lstrip("json").strip())
                    if isinstance(raw_obj, dict) and isinstance(raw_obj.get("p_sound"), bool):
                        parsed = None
                except Exception:
                    pass
            if meta.get("tool_used"):
                status = "tool_attempt"
            elif meta.get("error") == "timeout":
                status = "timeout"
            elif meta.get("rc") != 0 or meta.get("is_error") or not meta.get("pin_ok", True):
                status = "client_error"
            elif parsed is None:
                status = "malformed"
            else:
                status = "ok"
            last_status = status
            row = {
                "req_id": rid,
                "item_id": req["item_id"],
                "task_id": req["task_id"],
                "variant": req["variant"],
                "y": req["y"],
                "model": model,
                "attempt": att,
                "status": status,
                "prompt_sha256": p_sha,
                "p": parsed["p"] if status == "ok" else None,
                "reason": parsed["reason"] if status == "ok" else "",
                "raw": raw[:1000],
                "meta": meta,
                "utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
            }
            with LOCK:
                with out_path.open("a") as fh:
                    fh.write(json.dumps(row, ensure_ascii=False, allow_nan=False) + "\n")
                    fh.flush()
            if status == "ok":
                return rid, "ok"
            time.sleep(2 * (att - start_att))
        return rid, last_status

    ok_cnt = 0
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, (rid, st) in enumerate(ex.map(handle, todo), 1):
            if st == "ok":
                ok_cnt += 1
            if i % 16 == 0 or i == len(todo):
                print(f"[Exp75 {model}] progress {i}/{len(todo)} (batch_ok={ok_cnt}, total_ok={len(done)+ok_cnt}/48)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=FRONTIER_MODELS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
