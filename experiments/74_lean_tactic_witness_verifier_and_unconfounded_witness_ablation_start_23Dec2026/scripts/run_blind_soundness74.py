#!/usr/bin/env python3
"""Exp 74 Part B: Unconfounded Soundness-Only Blind Judge Runner on Real VB256 (32 items x 3 models = 96 calls, $0.00).

Prompt is byte-identical to Exp 73 INSTR_WITNESS_71 with ONLY the witness_lean requirement removed.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime
import hashlib
import json
import math
import random
import re
import sys
import threading
import time
from pathlib import Path

E74 = Path(__file__).resolve().parents[1]
ROOT = E74.parents[1]
RES = E74 / "results"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt  # noqa: E402

SEED = 2026122374
LOCK = threading.Lock()
FENCE = chr(96) * 3

INSTR_BLIND_SOUNDNESS_71 = (
    "Below is a Python reference program and a candidate Lean 4 specification (proof body is 'sorry' and not assessed). "
    "Judge whether the specification theorem (Pre -> Post_prop) is SOUND (true for all inputs satisfying Pre). "
    "Do not use tools. Return ONLY JSON: "
    '{"p_sound": <0 to 1>, "verdict": "sound"|"unsound", "reason": "<one sentence>"}'
)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _extract_obj(obj: dict) -> dict | None:
    if not isinstance(obj, dict) or "p_sound" not in obj:
        return None
    raw_p = obj["p_sound"]
    if isinstance(raw_p, bool):
        return None
    p = float(raw_p)
    if not math.isfinite(p) or not (0.0 <= p <= 1.0):
        return None
    raw_v = obj.get("verdict")
    v = str(raw_v).lower().strip() if raw_v is not None else ""
    if v not in ("sound", "unsound"):
        return None
    schema_consistent = ((v == "sound") and (p >= 0.5)) or ((v == "unsound") and (p < 0.5))
    return {"p": p, "verdict": v, "schema_consistent": schema_consistent, "reason": str(obj.get("reason", ""))[:400]}


def parse_blind_json(raw: str) -> dict | None:
    if not raw:
        return None
    s = raw.strip()
    m = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", s, re.S)
    cands = [m.group(1), s] if m else [s]
    dec = json.JSONDecoder()
    for text in cands:
        try:
            res = _extract_obj(json.loads(text))
            if res is not None:
                return res
        except Exception:
            pass
        found = None
        for idx, ch in enumerate(text):
            if ch != "{":
                continue
            try:
                obj, _ = dec.raw_decode(text, idx)
                res = _extract_obj(obj)
                if res is not None:
                    found = res
            except Exception:
                continue
        if found is not None:
            return found
    return None


def build_queue() -> list[dict]:
    b71 = json.loads((ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/bank71.json").read_text())
    reqs = []
    for c in b71:
        if c["variant"] not in ("gold_equiv_rewrite", "subtle_unsound"):
            continue
        prompt = f"{INSTR_BLIND_SOUNDNESS_71}\n\n## Python source\n{FENCE}python\n{c['python_src']}\n{FENCE}\n\n## Candidate Lean 4 specification\n{FENCE}lean\n{c['cand_spec']}\n{FENCE}\n"
        reqs.append({
            "req_id": f"e71__{c['id']}",
            "source_id": c["id"],
            "task_id": c["task_id"],
            "variant": c["variant"],
            "y": c["y"],
            "prompt": prompt,
        })
    assert len(reqs) == 32
    rng = random.Random(SEED)
    rng.shuffle(reqs)
    return reqs


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    RES.mkdir(parents=True, exist_ok=True)
    reqs = build_queue()
    shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds74_{model}.jsonl"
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
    print(f"[Exp74 {model}] {len(done)}/32 done, {len(todo)} remaining", flush=True)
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
            parsed = parse_blind_json(raw)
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
                "source_id": req["source_id"],
                "task_id": req["task_id"],
                "variant": req["variant"],
                "y": req["y"],
                "model": model,
                "attempt": att,
                "status": status,
                "prompt_sha256": p_sha,
                "p": parsed["p"] if status == "ok" else None,
                "verdict": parsed["verdict"] if status == "ok" else "",
                "schema_consistent": parsed["schema_consistent"] if status == "ok" else False,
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
                print(f"[Exp74 {model}] progress {i}/{len(todo)} (batch_ok={ok_cnt}, total_ok={len(done)+ok_cnt}/32)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=FRONTIER_MODELS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
