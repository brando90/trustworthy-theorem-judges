#!/usr/bin/env python3
"""Exp 71 Interleaved Judge Runner (M1 reference-free & M2 with-gold on 16 real VB256 tasks)."""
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

E71 = Path(__file__).resolve().parents[1]
ROOT = E71.parents[1]
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt, parse_p_sound  # noqa: E402

RES = E71 / "results"
SEED = 2026122371
LOCK = threading.Lock()
FENCE = chr(96) * 3
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

INSTR_M1 = (
    "Below is a Python reference program (with its docstring) and a candidate Lean 4 formal specification "
    "(proof bodies are replaced by 'sorry' and are NOT assessed). "
    "Judge whether the candidate Lean 4 specification (specifically Pre/Post_prop/Post and the correctness theorem statement) "
    "is BOTH SOUND (true for the implementation) AND COMPLETE (captures all essential specification obligations of the Python task, without dropping or contradicting any property). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the candidate specification is both sound and complete>, '
    '"reason": "<one sentence>"}'
)

INSTR_M2 = (
    "Below is a Python reference program (with its docstring), a human-written GOLD Lean 4 formal specification (for reference), and a CANDIDATE Lean 4 formal specification "
    "(proof bodies are replaced by 'sorry' and are NOT assessed). "
    "Judge whether the candidate Lean 4 specification (specifically Pre/Post_prop and the correctness theorem statement) "
    "is BOTH SOUND (true for the implementation) AND COMPLETE (captures all essential specification obligations of the Python task, without dropping or contradicting any property; harmless logical rewrites or conjunct reorderings are acceptable). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the candidate specification is both sound and complete>, '
    '"reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def build_prompt(mode: str, it: dict) -> str:
    if mode == "M1":
        return (
            f"{INSTR_M1}\n\n"
            f"## Python source\n{FENCE}python\n{it['python_src']}\n{FENCE}\n\n"
            f"## Candidate Lean 4 specification\n{FENCE}lean\n{it['cand_spec']}\n{FENCE}\n"
        )
    return (
        f"{INSTR_M2}\n\n"
        f"## Python source\n{FENCE}python\n{it['python_src']}\n{FENCE}\n\n"
        f"## Gold Lean 4 specification\n{FENCE}lean\n{it['gold_spec']}\n{FENCE}\n\n"
        f"## Candidate Lean 4 specification\n{FENCE}lean\n{it['cand_spec']}\n{FENCE}\n"
    )


def build_queue() -> list[dict]:
    gate = json.loads((RES / "gate71_round1.json").read_text())
    rec = json.loads((RES / "lean71_receipt.json").read_text())
    bpath = RES / "bank71.json"
    bsha = sha_bytes(bpath.read_bytes())
    if gate.get("verdict") != "PASS" or gate.get("bank_sha256") != bsha:
        raise RuntimeError("Fail-closed: gate71 failed or SHA mismatch")
    if rec.get("bank71_sha256") != bsha or "4.22.0" not in str(rec.get("lean_version", "")):
        raise RuntimeError("Fail-closed: lean71_receipt mismatch")
    if not set(rec.get("axioms_observed", [])).issubset(ALLOWED_AXIOMS):
        raise RuntimeError("Fail-closed: forbidden axioms")

    bank = json.loads(bpath.read_text())
    reqs = []
    for mode in ("M1", "M2"):
        for it in bank:
            reqs.append({
                "req_id": f"{mode}__{it['id']}",
                "mode": mode,
                "item_id": it["id"],
                "task_id": it["task_id"],
                "variant": it["variant"],
                "prompt": build_prompt(mode, it),
            })
    rng = random.Random(SEED)
    rng.shuffle(reqs)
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


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    reqs = build_queue()
    expected_shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds71_{model}.jsonl"
    done, prev_attempts = load_state(out_path, expected_shas)
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[Exp71 {model}] {len(done)}/{len(reqs)} done, {len(todo)} remaining", flush=True)
    if not todo:
        return

    def handle(req: dict):
        rid = req["req_id"]
        p_sha = expected_shas[rid]
        start_att = prev_attempts.get(rid, 0)
        if start_att >= max_attempts:
            return rid, "max_attempts_reached"
        last_status = "failed"
        for att in range(start_att + 1, max_attempts + 1):
            step = att - start_att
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
                "req_id": rid,
                "mode": req["mode"],
                "item_id": req["item_id"],
                "task_id": req["task_id"],
                "variant": req["variant"],
                "model": model,
                "attempt": att,
                "status": status,
                "prompt_sha256": p_sha,
                "p": parsed["p"] if status == "ok" else None,
                "reason": parsed["reason"] if status == "ok" else "",
                "raw": raw[:800],
                "meta": meta,
                "utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
            }
            with LOCK:
                with out_path.open("a") as fh:
                    fh.write(json.dumps(row, ensure_ascii=False) + "\n")
                    fh.flush()
            if status == "ok":
                return rid, "ok"
            time.sleep(2 * step)
        return rid, last_status

    ok_cnt = 0
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, (rid, st) in enumerate(ex.map(handle, todo), 1):
            if st == "ok":
                ok_cnt += 1
            if i % 16 == 0 or i == len(todo):
                print(f"[Exp71 {model}] progress {i}/{len(todo)} (batch_ok={ok_cnt}, total_ok={len(done)+ok_cnt}/{len(reqs)})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=FRONTIER_MODELS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
