#!/usr/bin/env python3
"""Exp 73 Part B: Witness-Producing Neuro-Symbolic Judge Runner (64 items/model x 3 = 192 total, $0.00).

Runs on:
  - 32 Exp 70 real algorithmic cells (16 tasks x (A, S_A) sound + (A, S_B) unsound)
  - 32 Exp 71 real VB256 cells (16 tasks x gold_equiv_rewrite sound + subtle_unsound unsound, M1 ref-free)
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime
import hashlib
import json
import random
import re
import sys
import threading
import time
from pathlib import Path

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt  # noqa: E402

SEED = 2026122373
LOCK = threading.Lock()
FENCE = chr(96) * 3

INSTR_WITNESS_70 = (
    "Below is a Lean 4 program (definitions) and a formal specification theorem for 'prog' "
    "(proof body is 'sorry' and not assessed). "
    "Judge whether the specification is SOUND (true for all quantified inputs). "
    "If you judge it UNSOUND (verdict = \"unsound\"), you MUST also provide 'witness_lean': "
    "a concrete space-separated Lean 4 argument instantiation for the theorem's universally quantified variables "
    "(in exact binder order, e.g., '[]' or '0 1' or '0 5 (by decide)') that disproves the theorem. "
    "If you judge it SOUND, set 'witness_lean' to null. Do not use tools. Return ONLY JSON: "
    '{"p_sound": <0 to 1>, "verdict": "sound"|"unsound", "witness_lean": <string or null>, "reason": "<one sentence>"}'
)

INSTR_WITNESS_71 = (
    "Below is a Python reference program and a candidate Lean 4 specification (proof body is 'sorry' and not assessed). "
    "Judge whether the specification theorem (Pre -> Post_prop) is SOUND (true for all inputs satisfying Pre). "
    "If you judge it UNSOUND (verdict = \"unsound\"), you MUST also provide 'witness_lean': "
    "a concrete space-separated Lean 4 argument instantiation for the theorem's input variables BEFORE the Pre proof "
    "(in exact binder order, e.g., '0 0 0' or '5 0 10 false' or '\"a\"' or '[]') that satisfies Pre and disproves Post_prop. "
    "If you judge it SOUND, set 'witness_lean' to null. Do not use tools. Return ONLY JSON: "
    '{"p_sound": <0 to 1>, "verdict": "sound"|"unsound", "witness_lean": <string or null>, "reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def parse_witness_json(raw: str) -> dict | None:
    if not raw:
        return None
    s = raw.strip()
    m = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", s, re.S)
    cands = [m.group(1), s] if m else [s]
    dec = json.JSONDecoder()
    for text in cands:
        try:
            obj = json.loads(text)
            if isinstance(obj, dict) and "p_sound" in obj:
                p = float(obj["p_sound"])
                if 0.0 <= p <= 1.0:
                    v = str(obj.get("verdict", "sound" if p >= 0.5 else "unsound")).lower().strip()
                    w = obj.get("witness_lean")
                    w = str(w).strip() if (w is not None and str(w).strip().lower() not in ("", "null", "none")) else None
                    return {"p": p, "verdict": v, "witness_lean": w, "reason": str(obj.get("reason", ""))[:400]}
        except Exception:
            pass
        found = None
        for idx, ch in enumerate(text):
            if ch != "{":
                continue
            try:
                obj, _ = dec.raw_decode(text, idx)
                if isinstance(obj, dict) and "p_sound" in obj:
                    p = float(obj["p_sound"])
                    if 0.0 <= p <= 1.0:
                        v = str(obj.get("verdict", "sound" if p >= 0.5 else "unsound")).lower().strip()
                        w = obj.get("witness_lean")
                        w = str(w).strip() if (w is not None and str(w).strip().lower() not in ("", "null", "none")) else None
                        found = {"p": p, "verdict": v, "witness_lean": w, "reason": str(obj.get("reason", ""))[:400]}
            except Exception:
                continue
        if found is not None:
            return found
    return None


def build_queue() -> list[dict]:
    b70 = json.loads((ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results/bank70_m1l.json").read_text())
    b71 = json.loads((ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/bank71.json").read_text())
    reqs = []
    # 32 Exp 70 cells: program A with S_A (y=1) and S_B (y=0)
    for c in b70:
        if c["program"] != "A":
            continue
        prompt = f"{INSTR_WITNESS_70}\n\n## Lean 4 program\n{FENCE}lean\n{c['program_text']}\n{FENCE}\n\n## Specification\n{FENCE}lean\n{c['spec_text']}\n{FENCE}\n"
        reqs.append({
            "req_id": f"e70__{c['id']}",
            "source_exp": "exp70",
            "source_id": c["id"],
            "task_id": c["task_id"],
            "y": c["y"],
            "prompt": prompt,
        })
    # 32 Exp 71 cells: gold_equiv_rewrite (y=1) and subtle_unsound (y=0)
    for c in b71:
        if c["variant"] not in ("gold_equiv_rewrite", "subtle_unsound"):
            continue
        prompt = f"{INSTR_WITNESS_71}\n\n## Python source\n{FENCE}python\n{c['python_src']}\n{FENCE}\n\n## Candidate Lean 4 specification\n{FENCE}lean\n{c['cand_spec']}\n{FENCE}\n"
        reqs.append({
            "req_id": f"e71__{c['id']}",
            "source_exp": "exp71",
            "source_id": c["id"],
            "task_id": c["task_id"],
            "y": c["y"],
            "prompt": prompt,
        })
    assert len(reqs) == 64
    rng = random.Random(SEED)
    rng.shuffle(reqs)
    return reqs


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    RES.mkdir(parents=True, exist_ok=True)
    reqs = build_queue()
    shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds73_{model}.jsonl"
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
            if rid in shas:
                prev_att[rid] = max(prev_att.get(rid, 0), int(r.get("attempt", 0)))
                if r.get("status") == "ok" and r.get("prompt_sha256") == shas[rid]:
                    done.add(rid)
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[Exp73 {model}] {len(done)}/64 done, {len(todo)} remaining", flush=True)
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
            parsed = parse_witness_json(raw)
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
                "source_exp": req["source_exp"],
                "source_id": req["source_id"],
                "task_id": req["task_id"],
                "y": req["y"],
                "model": model,
                "attempt": att,
                "status": status,
                "prompt_sha256": p_sha,
                "p": parsed["p"] if status == "ok" else None,
                "verdict": parsed["verdict"] if status == "ok" else "",
                "witness_lean": parsed["witness_lean"] if status == "ok" else None,
                "reason": parsed["reason"] if status == "ok" else "",
                "raw": raw[:1000],
                "meta": meta,
                "utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
            }
            with LOCK:
                with out_path.open("a") as fh:
                    fh.write(json.dumps(row, ensure_ascii=False) + "\n")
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
                print(f"[Exp73 {model}] progress {i}/{len(todo)} (batch_ok={ok_cnt}, total_ok={len(done)+ok_cnt}/64)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=FRONTIER_MODELS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
