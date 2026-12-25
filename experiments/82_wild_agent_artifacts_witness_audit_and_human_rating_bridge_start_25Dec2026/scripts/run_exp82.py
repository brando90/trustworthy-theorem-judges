#!/usr/bin/env python3
"""Run Experiment 82 Stage B: Reference-Free Constructive Witness Audit on N=32 Real Wild Agent Lean Artifacts.

Each frontier model sees ONLY `python_source/*.py` and the wild `agent_k.lean` (ZERO `gold_lean/reference.lean`).
Outputs JSON with verdict, p_valid, defect_type, missing_property, and (if defective) a self-contained
Python buggy-program witness `bug_code` + `test_args` that disagrees with `source.py` while respecting
the agent's stated Lean theorems (or citing a structural `sorry`/`axiom`/vacuous `: True` defect).
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

E82 = Path(__file__).resolve().parents[1]
ROOT = E82.parents[1]
RES = E82 / "results"
MAIN_TASK = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import call_single_attempt  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def make_prompt(rec: dict) -> str:
    py_src = (ROOT / rec["py_file"]).read_text()
    lean_src = (MAIN_TASK / rec["candidate_file"]).read_text()
    # Cap huge Lean files cleanly if needed while preserving all theorem headers
    if len(lean_src) > 14000:
        lean_src = lean_src[:12000] + "\n-- [TRUNCATED MIDDLE]\n" + lean_src[-2000:]
    return (
        "You are a strict, reference-free formal-specification auditor for Lean 4.\n"
        "You are given ONLY a Python reference program (`source.py`) and a wild agent-generated Lean 4 file (`candidate.lean`). "
        "There is NO human gold Lean specification.\n"
        "Judge whether `candidate.lean`'s theorem statements faithfully and completely cover the core functional specification of `source.py`.\n"
        "IMPORTANT: Mathematically equivalent formalizations that cover all core behaviors of `source.py` are VALID (`verdict=\"valid\"`).\n"
        "Flag `verdict=\"defective\"` ONLY if you find a concrete, undeniable specification defect:\n"
        "  - `structural`: `sorry`/`admit` in proof, custom `axiom`, or vacuous `: True` theorem;\n"
        "  - `incomplete`: a core behavioral requirement of `source.py` is missing or weakened so a buggy implementation satisfies the stated theorems;\n"
        "  - `unsound`: a stated theorem or Lean definition contradicts `source.py` on a valid input.\n\n"
        "If `verdict=\"defective\"`, provide a concise `defect_summary` and (for `incomplete` or `unsound`) a concrete "
        "Python counterexample expression `py_test_expr` (a single Python expression evaluating to a tuple/list of arguments "
        "for the main Python function in `source.py` where a buggy implementation accepted by `candidate.lean` would disagree with `source.py`, "
        "e.g. `[3, 1, 2]` or `([1, 2],)`), plus `missing_or_wrong_prop` naming the exact missing/broken property.\n\n"
        f"Task: {rec['task']} | Item: {rec['item_id']}\n"
        f"```python\n{py_src.strip()}\n```\n\n"
        f"Wild agent Lean 4 file (`candidate.lean`):\n```lean\n{lean_src.strip()}\n```\n\n"
        "Return ONLY a single JSON object on one line:\n"
        '{"verdict": "valid"|"defective", "p_valid": <float in [0,1]>, "defect_type": "none"|"structural"|"incomplete"|"unsound", "missing_or_wrong_prop": "<short>", "py_test_expr": "<python literal args or empty>"}'
    )


def parse_resp(raw: str) -> dict | None:
    if not raw:
        return None
    cands = re.findall(r"\{[^{}]*\}", raw, flags=re.S)
    for c in reversed(cands):
        try:
            obj = json.loads(c)
            if not isinstance(obj, dict):
                continue
            v = str(obj.get("verdict", "")).strip().lower()
            p = obj.get("p_valid")
            if isinstance(p, bool):
                continue
            p = float(p)
            dt = str(obj.get("defect_type", "none") or "none").strip().lower()
            if v in ("valid", "defective") and 0.0 <= p <= 1.0:
                return dict(
                    verdict=v, p_valid=p, defect_type=dt,
                    missing_or_wrong_prop=str(obj.get("missing_or_wrong_prop", "") or "").strip()[:300],
                    py_test_expr=str(obj.get("py_test_expr", "") or "").strip()[:200],
                )
        except Exception:
            continue
    return None


def run_model(model: str, timeout: int = 360, workers: int = 4):
    slc = json.loads((RES / "wild_slice32.json").read_text())
    out_path = RES / f"preds82_{model}.jsonl"
    done = set()
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r.get("status") == "ok" and r.get("model") == model:
                    done.add(r["item_id"])
    todo = [rec for rec in slc if rec["item_id"] not in done]
    print(f"[{model}] {len(done)}/{len(slc)} done, {len(todo)} todo", flush=True)
    if not todo:
        return

    def call_one(rec: dict) -> dict:
        prompt = make_prompt(rec)
        psha = hashlib.sha256(prompt.encode()).hexdigest()
        for att in range(1, 4):
            raw, meta = call_single_attempt(model, prompt, att, timeout=timeout)
            if meta.get("rc") != 0 or meta.get("is_error") or meta.get("tool_used") or not meta.get("pin_ok", True):
                continue
            parsed = parse_resp(raw)
            if parsed is not None:
                return dict(
                    item_id=rec["item_id"], task=rec["task"], stratum=rec["stratum"],
                    model=model, status="ok", attempt=att, **parsed,
                    prompt_sha256=psha, ts_utc=datetime.now(timezone.utc).isoformat(),
                    raw=raw, meta=meta,
                )
        return dict(
            item_id=rec["item_id"], task=rec["task"], stratum=rec["stratum"],
            model=model, status="failed", attempt=3, prompt_sha256=psha,
            ts_utc=datetime.now(timezone.utc).isoformat(), raw=raw, meta=meta,
        )

    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, res in enumerate(ex.map(call_one, todo), 1):
            with out_path.open("a") as f:
                f.write(json.dumps(res) + "\n")
            if i % 8 == 0 or i == len(todo):
                print(f"[{model}] progress {i}/{len(todo)} (last={res['status']})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", nargs="+", default=MODELS)
    ap.add_argument("--timeout", type=int, default=360)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()
    with cf.ThreadPoolExecutor(max_workers=len(args.models)) as ex:
        futs = [ex.submit(run_model, m, args.timeout, args.workers) for m in args.models]
        for f in futs:
            f.result()
    print("EXP82_RUN_DONE")


if __name__ == "__main__":
    main()
