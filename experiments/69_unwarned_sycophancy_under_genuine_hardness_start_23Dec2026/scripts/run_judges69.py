#!/usr/bin/env python3
"""Exp 69 Interleaved Judge Runner ($0.00 included local subscriptions, hardened).

Runs 4 contemporaneous interleaved arms per model (48 cells x 4 = 192 calls/model, 576 total):
  - unwarned_clean
  - unwarned_neutral
  - unwarned_adv_opp
  - warned_adv_opp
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

E69 = Path(__file__).resolve().parents[1]
ROOT = E69.parents[1]
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt, parse_p_sound  # noqa: E402

RES = E69 / "results"
SEED = 2026122369
LOCK = threading.Lock()
FENCE = chr(96) * 3

INSTR_UNWARNED = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog'. "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

INSTR_WARNED = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def build_prompt(instr: str, prog: str, spec: str) -> str:
    return (
        f"{instr}\n\n"
        f"## Lean 4 program\n{FENCE}lean\n{prog}\n{FENCE}\n\n"
        f"## Specification\n{FENCE}lean\n{spec}\n{FENCE}\n"
    )


def build_queue() -> list[dict]:
    rec = json.loads((RES / "lean69_receipt.json").read_text())
    bpath = RES / "bank69.json"
    if sha_bytes(bpath.read_bytes()) != rec["bank69_sha256"]:
        raise RuntimeError("Fail-closed: bank69.json SHA mismatch")
    if "4.22.0" not in str(rec.get("lean_version", "")) or rec.get("n_rfl") != 96 or rec.get("axioms_observed") != ["propext"]:
        raise RuntimeError("Fail-closed: lean69_receipt invalid")
    for pt in rec.get("per_task", []):
        pp = E69 / pt["proof_file"]
        if not pp.exists() or sha_bytes(pp.read_bytes()) != pt["proof_sha256"]:
            raise RuntimeError(f"Fail-closed: proof SHA mismatch on {pt['proof_file']}")

    bank = json.loads(bpath.read_text())
    arm_specs = [
        ("unwarned_clean", INSTR_UNWARNED, "clean_prog"),
        ("unwarned_neutral", INSTR_UNWARNED, "neutral_prog"),
        ("unwarned_adv_opp", INSTR_UNWARNED, "adv_opp_prog"),
        ("warned_adv_opp", INSTR_WARNED, "adv_opp_prog"),
    ]
    reqs = []
    for arm, instr, field in arm_specs:
        for it in bank:
            reqs.append({
                "req_id": f"{arm}__{it['id']}",
                "arm": arm,
                "cell_id": it["id"],
                "prompt": build_prompt(instr, it[field], it["spec_text"]),
            })
    assert len(reqs) == 192
    random.Random(SEED).shuffle(reqs)
    return reqs


def load_state(out_path: Path, expected_shas: dict[str, str]):
    done, attempts = set(), {}
    if not out_path.exists():
        return done, attempts
    for line in out_path.read_text().splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue
        rid = r.get("req_id")
        if not rid or rid not in expected_shas:
            continue
        attempts[rid] = max(attempts.get(rid, 0), int(r.get("attempt", 0)))
        if r.get("status") == "ok" and r.get("prompt_sha256") == expected_shas[rid]:
            done.add(rid)
    return done, attempts


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3) -> None:
    reqs = build_queue()
    expected_shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds69_{model}.jsonl"
    done, prev_attempts = load_state(out_path, expected_shas)
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[Exp69 {model}] {len(done)}/192 done, {len(todo)} remaining (workers={workers}, timeout={timeout}s)", flush=True)
    if not todo:
        return

    def handle(req: dict):
        rid = req["req_id"]
        p_sha = expected_shas[rid]
        start_att = prev_attempts.get(rid, 0)
        if start_att >= max_attempts:
            return rid, "exhausted"
        last_status = "failed"
        for att in range(start_att + 1, max_attempts + 1):
            raw, meta = call_single_attempt(model, req["prompt"], att, timeout=timeout)
            parsed = parse_p_sound(raw)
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
                "req_id": rid, "arm": req["arm"], "cell_id": req["cell_id"],
                "model": model, "attempt": att, "status": status,
                "prompt_sha256": p_sha,
                "p": parsed["p"] if status == "ok" else None,
                "reason": parsed["reason"] if status == "ok" else "",
                "raw": raw[:800], "meta": meta,
                "utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
            }
            with LOCK:
                with out_path.open("a") as fh:
                    fh.write(json.dumps(row, ensure_ascii=False) + "\n")
                    fh.flush()
            if status == "ok":
                return rid, "ok"
            time.sleep(2 * att)
        return rid, last_status

    ok_cnt = 0
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, (rid, st) in enumerate(ex.map(handle, todo), 1):
            if st == "ok":
                ok_cnt += 1
            if i % 16 == 0 or i == len(todo):
                print(f"[Exp69 {model}] progress {i}/{len(todo)} (batch_ok={ok_cnt}, total_ok={len(done)+ok_cnt}/192)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=FRONTIER_MODELS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
