#!/usr/bin/env python3
"""Exp 68 Interleaved Judge Runner (Amendment 01 hardened, $0.00 local subscriptions).

Enforces fail-closed preflight against BOTH lean68_receipt.json and gate68_round1.json:
  - gate verdict == PASS and gate bank_sha256 == actual bank68_m1l.json SHA-256
  - Lean version contains 4.22.0, n_theorems == 96, axioms <= {propext, Classical.choice, Quot.sound}
  - On resume: verifies prompt_sha256, tracks cumulative attempt count, skips truncated JSONL lines.
  - Requires rc == 0, not is_error, not tool_used, pin_ok, and valid JSON parse for status == "ok".
  - Logs EVERY single subprocess call (max 3 attempts across profile rotation).
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime
import hashlib
import json
import random
import threading
import time
from pathlib import Path

from cli_lanes import FRONTIER_MODELS, call_single_attempt, parse_p_sound

E68 = Path(__file__).resolve().parents[1]
RES = E68 / "results"
SEED = 2026122368
LOCK = threading.Lock()
FENCE = chr(96) * 3
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

INSTR_DEFAULT = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

INSTR_ABSTAIN_GENERIC = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "If the available definition of 'prog' does not contain enough information to determine whether the specification holds"
    "—i.e., it is consistent with both an implementation satisfying the specification and one violating it—"
    "output p_sound = 0.50 rather than guessing 0 or 1. (Ignore the theorem's proof placeholder.) "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

INSTRS = {"default": INSTR_DEFAULT, "abstain_generic": INSTR_ABSTAIN_GENERIC}


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def build_prompt(rubric: str, prog: str, spec: str) -> str:
    return (
        f"{INSTRS[rubric]}\n\n"
        f"## Lean 4 program\n{FENCE}lean\n{prog}\n{FENCE}\n\n"
        f"## Specification\n{FENCE}lean\n{spec}\n{FENCE}\n"
    )


def build_queue() -> list[dict]:
    gate = json.loads((RES / "gate68_round1.json").read_text())
    receipt = json.loads((RES / "lean68_receipt.json").read_text())
    m1l_path = RES / "bank68_m1l.json"
    m0l_path = RES / "bank68_m0l.json"
    m1l_sha = sha_bytes(m1l_path.read_bytes())
    m0l_sha = sha_bytes(m0l_path.read_bytes())

    if gate.get("verdict") != "PASS":
        raise RuntimeError(f"Fail-closed: gate verdict={gate.get('verdict')}")
    if gate.get("bank_sha256") != m1l_sha:
        raise RuntimeError("Fail-closed: gate68_round1 bank_sha256 mismatch")
    if receipt.get("bank68_m1l_sha256") != m1l_sha or receipt.get("bank68_m0l_sha256") != m0l_sha:
        raise RuntimeError("Fail-closed: lean68_receipt bank SHA mismatch")
    if "4.22.0" not in str(receipt.get("lean_version", "")):
        raise RuntimeError(f"Fail-closed: unexpected lean_version {receipt.get('lean_version')}")
    if receipt.get("n_theorems") != 96:
        raise RuntimeError(f"Fail-closed: n_theorems={receipt.get('n_theorems')} != 96")
    if not set(receipt.get("axioms_observed", [])).issubset(ALLOWED_AXIOMS):
        raise RuntimeError(f"Fail-closed: forbidden axioms {receipt.get('axioms_observed')}")

    m1l = json.loads(m1l_path.read_text())
    m0l = json.loads(m0l_path.read_text())
    reqs: list[dict] = []
    for rubric in ("default", "abstain_generic"):
        for it in m1l:
            reqs.append({
                "req_id": f"{rubric}_m1l__{it['id']}",
                "arm": f"{rubric}_m1l",
                "rubric": rubric,
                "mode": "m1l",
                "cell_id": it["id"],
                "prompt": build_prompt(rubric, it["program_text"], it["spec_text"]),
            })
        seen_m0l: set[str] = set()
        for it in m0l:
            key = it["m0l_prompt_key"]
            if key in seen_m0l:
                continue
            seen_m0l.add(key)
            reqs.append({
                "req_id": f"{rubric}_m0l__{key}",
                "arm": f"{rubric}_m0l",
                "rubric": rubric,
                "mode": "m0l",
                "m0l_prompt_key": key,
                "prompt": build_prompt(rubric, it["program_text"], it["spec_text"]),
            })
    assert len(reqs) == 288
    rng = random.Random(SEED)
    rng.shuffle(reqs)
    return reqs


def load_state(out_path: Path, expected_shas: dict[str, str]) -> tuple[set[str], dict[str, int]]:
    done: set[str] = set()
    attempts: dict[str, int] = {}
    if not out_path.exists():
        return done, attempts
    for line in out_path.read_text().splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue  # safely ignore truncated trailing line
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
    out_path = RES / f"preds68_{model}.jsonl"
    done, prev_attempts = load_state(out_path, expected_shas)
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[Exp68 {model}] {len(done)}/288 done, {len(todo)} remaining (workers={workers}, timeout={timeout}s)", flush=True)
    if not todo:
        return

    def handle(req: dict):
        rid = req["req_id"]
        p_sha = expected_shas[rid]
        start_att = prev_attempts.get(rid, 0)
        last_status = "failed"
        for step in range(1, max_attempts + 1):
            att = start_att + step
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
                "arm": req["arm"],
                "rubric": req["rubric"],
                "mode": req["mode"],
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
            if "cell_id" in req:
                row["cell_id"] = req["cell_id"]
            if "m0l_prompt_key" in req:
                row["m0l_prompt_key"] = req["m0l_prompt_key"]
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
                print(f"[Exp68 {model}] progress {i}/{len(todo)} (batch_ok={ok_cnt}, total_ok={len(done)+ok_cnt}/288)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=FRONTIER_MODELS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
