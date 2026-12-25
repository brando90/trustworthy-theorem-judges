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
            raw, meta = call_single_attempt(model, req["prompt"], att, timeout=timeout)
            parsed = parse_p_sound(raw)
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
            row = dict(
                utc=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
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
                p_sound=(parsed["p"] if status == "ok" else None),
                reason=(parsed["reason"] if status == "ok" else ""),
                prompt_sha256=p_sha,
                raw=raw[:1000],
                meta=meta,
            )
            with LOCK:
                with out_path.open("a") as f:
                    f.write(json.dumps(row, ensure_ascii=False, allow_nan=False) + "\n")
                    f.flush()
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
                print(f"[Exp79 {model}] progress {i}/{len(todo)} (new ok={ok_cnt})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=list(FRONTIER_MODELS))
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
