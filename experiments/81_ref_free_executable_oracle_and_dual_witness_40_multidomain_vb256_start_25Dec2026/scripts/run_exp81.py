#!/usr/bin/env python3
"""Run Experiment 81 across 3 frontier companies ($0.00 local subscriptions):
  - Arm 1 (`M1_equiv`): text-only reference-free equivalence-instructed judge (ZERO gold Lean spec)
  - Arm 2 (`M1_RefFree_DualWitness`): Reference-Free Dual-Channel Executable-Oracle + Lean 4.22 Witness Judge (ZERO gold Lean spec)
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import re
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

E81 = Path(__file__).resolve().parents[1]
ROOT = E81.parents[1]
RES = E81 / "results"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import call_single_attempt, parse_p_sound  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def prompt_m1_equiv(it: dict) -> str:
    return (
        "You are a strict formal-specification judge for Lean 4.\n"
        "You are given an executable Python reference program (`source.py`), its Lean 4 function definition, "
        "and a CANDIDATE Lean 4 specification (`Post_prop`). You are NOT given a human gold Lean specification.\n"
        "IMPORTANT: Mathematically equivalent rewrites (e.g., reordered conjuncts/disjuncts, commutative algebra) "
        "that uniquely specify the exact same input-output behavior as `source.py` under its precondition are VALID (y = 1).\n"
        "A specification is DEFECTIVE (y = 0) if it is either:\n"
        "  (a) UNSOUND: false for the true function on some valid input, OR\n"
        "  (b) INCOMPLETE: weakened so a buggy implementation differing from `source.py` on a valid input still satisfies `Post_prop`.\n\n"
        f"Task: {it['task_id']} ({it['domain']})\n"
        f"```python\n{it['python_source'].strip()}\n```\n\n"
        f"Lean 4 function:\n```lean\n{it['fn_def']}\n```\n\n"
        f"Precondition:\n```lean\ndef Pre {it['args_decl']} : Prop := {it['pre_body']}\n```\n\n"
        f"CANDIDATE Lean 4 specification:\n```lean\n{it['cand_spec']}\n```\n\n"
        'Return ONLY a single JSON object on one line: {"p_sound": <float in [0,1] probability that CANDIDATE is both sound and complete>}.'
    )


def prompt_reffree_witness(it: dict) -> str:
    return (
        "You are a constructive formal-specification verifier for Lean 4.\n"
        "You are given ONLY an executable Python program (`source.py`), its Lean 4 function definition, "
        "and a CANDIDATE Lean 4 specification (`Post_prop`). There is NO human gold Lean specification.\n"
        "Your output will be checked by an automated executable Python oracle + Lean 4.22.0 kernel verifier:\n"
        "  - If `Post_prop` is mathematically equivalent to `source.py` (sound AND complete under `Pre`, even if rewritten), set verdict=\"valid\".\n"
        "  - If `Post_prop` is UNSOUND (false for the Lean function on some input satisfying `Pre`), set verdict=\"unsound\" and provide concrete space-separated witness arguments `x_args` matching parameter order "
        f"`{it['args_decl']}` (using Lean literals: non-negative integers or `true`/`false`).\n"
        "  - If `Post_prop` is INCOMPLETE (accepts a wrong implementation differing from `source.py` under `Pre`), set verdict=\"incomplete\" and provide:\n"
        f"      (1) `f_bug_body`: a single-line Lean 4 expression body for `fun {it['f_bug_params']} => <f_bug_body>` (using only standard Nat/Bool ops, `if ... then ... else ...`, `decide (...)`, no `sorry`), AND\n"
        f"      (2) `x_diff`: concrete space-separated valid input arguments matching `{it['args_decl']}` where `f_bug` disagrees with `{it['fn_name']}` / `source.py`.\n\n"
        f"Task: {it['task_id']} ({it['domain']})\n"
        f"```python\n{it['python_source'].strip()}\n```\n\n"
        f"Lean 4 function:\n```lean\n{it['fn_def']}\n```\n\n"
        f"Precondition:\n```lean\ndef Pre {it['args_decl']} : Prop := {it['pre_body']}\n```\n\n"
        f"CANDIDATE Lean 4 specification:\n```lean\n{it['cand_spec']}\n```\n\n"
        "Return ONLY a single JSON object on one line:\n"
        '{"verdict": "valid"|"unsound"|"incomplete", "p_sound": <float in [0,1]>, "x_args": "<if unsound else empty>", "f_bug_body": "<if incomplete else empty>", "x_diff": "<if incomplete else empty>"}'
    )


def parse_witness_json(raw: str) -> dict | None:
    if not raw:
        return None
    # Find last JSON object in raw output
    cands = re.findall(r"\{[^{}]*\}", raw, flags=re.S)
    for c in reversed(cands):
        try:
            obj = json.loads(c)
            if not isinstance(obj, dict):
                continue
            v = str(obj.get("verdict", "")).strip().lower()
            p = obj.get("p_sound")
            if isinstance(p, bool):
                continue
            p = float(p)
            def _norm_arg(val):
                if val is None:
                    return ""
                if isinstance(val, list):
                    return " ".join(("true" if x else "false") if isinstance(x, bool) else str(x) for x in val)
                if isinstance(val, bool):
                    return "true" if val else "false"
                return str(val).strip()

            if v in ("valid", "unsound", "incomplete") and 0.0 <= p <= 1.0:
                return dict(
                    verdict=v, p_sound=p,
                    x_args=_norm_arg(obj.get("x_args")),
                    f_bug_body=_norm_arg(obj.get("f_bug_body")),
                    x_diff=_norm_arg(obj.get("x_diff")),
                )
        except Exception:
            continue
    return None


def build_queue() -> list[dict]:
    bank = json.loads((RES / "bank81.json").read_text())
    reqs = []
    for it in bank:
        reqs.append(dict(req_id=f"M1_equiv__{it['id']}", mode="M1_equiv", item_id=it["id"], prompt=prompt_m1_equiv(it)))
        reqs.append(dict(req_id=f"M1_RefFree_DualWitness__{it['id']}", mode="M1_RefFree_DualWitness", item_id=it["id"], prompt=prompt_reffree_witness(it)))
    return reqs


def run_model(model: str, timeout: int = 360, workers: int = 6):
    out_path = RES / f"preds81_{model}.jsonl"
    reqs = build_queue()
    done = set()
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") == "ok" and r.get("model") == model:
                done.add(r["req_id"])
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[{model}] {len(done)}/{len(reqs)} done, {len(todo)} todo", flush=True)
    if not todo:
        return

    def call_one(req: dict) -> dict:
        psha = hashlib.sha256(req["prompt"].encode()).hexdigest()
        for att in range(1, 4):
            raw, meta = call_single_attempt(model, req["prompt"], att, timeout=timeout)
            if meta.get("rc") != 0 or meta.get("is_error") or meta.get("tool_used") or not meta.get("pin_ok", True):
                continue
            if req["mode"] == "M1_equiv":
                p_obj = parse_p_sound(raw)
                p_val = p_obj["p"] if isinstance(p_obj, dict) and "p" in p_obj else p_obj
                if p_val is not None and not isinstance(p_val, bool):
                    return dict(
                        req_id=req["req_id"], mode=req["mode"], item_id=req["item_id"],
                        model=model, status="ok", attempt=att, p_sound=float(p_val),
                        prompt_sha256=psha, ts_utc=datetime.now(timezone.utc).isoformat(),
                        raw=raw, meta=meta,
                    )
            else:
                parsed = parse_witness_json(raw)
                if parsed is not None:
                    return dict(
                        req_id=req["req_id"], mode=req["mode"], item_id=req["item_id"],
                        model=model, status="ok", attempt=att, **parsed,
                        prompt_sha256=psha, ts_utc=datetime.now(timezone.utc).isoformat(),
                        raw=raw, meta=meta,
                    )
        return dict(
            req_id=req["req_id"], mode=req["mode"], item_id=req["item_id"],
            model=model, status="failed", attempt=3, prompt_sha256=psha,
            ts_utc=datetime.now(timezone.utc).isoformat(), raw=raw, meta=meta,
        )

    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, res in enumerate(ex.map(call_one, todo), 1):
            with out_path.open("a") as f:
                f.write(json.dumps(res) + "\n")
            if i % 20 == 0 or i == len(todo):
                print(f"[{model}] progress {i}/{len(todo)} (last={res['status']})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", nargs="+", default=MODELS)
    ap.add_argument("--timeout", type=int, default=360)
    ap.add_argument("--workers", type=int, default=6)
    args = ap.parse_args()
    with cf.ThreadPoolExecutor(max_workers=len(args.models)) as ex:
        futs = [ex.submit(run_model, m, args.timeout, args.workers) for m in args.models]
        for f in futs:
            f.result()
    print("EXP81_RUN_DONE")


if __name__ == "__main__":
    main()
