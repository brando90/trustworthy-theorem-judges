#!/usr/bin/env python3
"""Exp 80 (AMENDMENT_01): 3-company Constructive Dual-Channel Witness Judge Runner (216 calls = 72 items x 3 models, $0.00)."""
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

E80 = Path(__file__).resolve().parents[1]
ROOT = E80.parents[1]
RES = E80 / "results"
BANK79 = ROOT / "experiments/79_vb256_cue_free_wrong_program_certified_completeness_start_25Dec2026/results/bank79.json"

sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
from cli_lanes import FRONTIER_MODELS, call_single_attempt  # noqa: E402

SEED = 2026122580
LOCK = threading.Lock()
FENCE = chr(96) * 3


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def norm_witness_field(v) -> str | None:
    if v is None:
        return None
    if isinstance(v, bool):
        return "true" if v else "false"
    s = str(v).strip()
    if not s or s.lower() == "null":
        return None
    return s


def parse_dual_json(raw: str) -> tuple[dict | None, bool]:
    if not raw:
        return None, False
    m = re.search(r"\{[^{}]*\"p_valid\"[^{}]*\}", raw, re.S)
    if not m:
        m = re.search(r"\{.*\}", raw, re.S)
    if not m:
        return None, False
    try:
        obj = json.loads(m.group(0))
    except ValueError:
        return None, False
    if "p_valid" not in obj or isinstance(obj["p_valid"], bool):
        return None, False
    try:
        pv = float(obj["p_valid"])
    except (TypeError, ValueError):
        return None, False
    if not (0.0 <= pv <= 1.0):
        return None, False
    dt = str(obj.get("defect_type", "none")).strip().lower()
    if dt not in ("none", "unsound", "incomplete"):
        dt = "none" if pv >= 0.5 else "unsound"
    return dict(
        p_valid=pv,
        defect_type=dt,
        witness_input=norm_witness_field(obj.get("witness_input")),
        witness_bug_body=norm_witness_field(obj.get("witness_bug_body")),
        reason=str(obj.get("reason", ""))[:400],
    ), True


def build_queue() -> list[dict]:
    bank = json.loads(BANK79.read_text())
    reqs = []
    for it in bank:
        ret = it["fn_sig"].split(" : ")[-1].strip()
        ad = it["args_decl"]
        instr = (
            "Below is a Python reference program, a gold Lean 4 formal specification, and a candidate Lean 4 formal specification "
            "(proof bodies are 'sorry' and NOT assessed). "
            "Judge whether the candidate Lean 4 specification is BOTH SOUND (true for the implementation) AND COMPLETE "
            "(equivalent to the gold specification; harmless logical rewrites or conjunct reorderings are acceptable).\n"
            "If the candidate is DEFECTIVE (p_valid < 0.5), provide a machine-checkable Lean 4 witness:\n"
            f"- If UNSOUND (defect_type = \"unsound\"): provide `witness_input`, a space-separated Lean 4 argument tuple matching `{ad}` "
            f"(e.g. `0 1` or `\"a\" \"\" \"\"` or `[1, 2]`) that satisfies `Pre` and makes `Post_prop` FALSE on `{it['fn_name']}`.\n"
            f"- If INCOMPLETE / WEAKENED (defect_type = \"incomplete\"): provide BOTH:\n"
            f"  (1) `witness_bug_body`: a single-line pure Lean 4 expression (NO `sorry`, `by`, `def`, `axiom`, `;`, comments, or newlines) "
            f"for the body of `def f_bug {ad} : {ret} := <witness_bug_body>` such that `f_bug` SATISFIES the candidate `Post_prop` for all `Pre` inputs, AND\n"
            f"  (2) `witness_input`: a space-separated Lean 4 argument tuple matching `{ad}` where `f_bug` VIOLATES the gold `Post_prop`.\n"
            "- If VALID (defect_type = \"none\"): set `witness_input` and `witness_bug_body` to null.\n"
            "Do not use tools. Return ONLY a single JSON object:\n"
            '{"p_valid": <0..1>, "defect_type": "none"|"unsound"|"incomplete", '
            '"witness_input": <string or null>, "witness_bug_body": <string or null>, "reason": "<one sentence>"}'
        )
        prompt = (
            f"{instr}\n\n"
            f"## Python source\n{FENCE}python\n{it['python_src']}\n{FENCE}\n\n"
            f"## Gold Lean 4 specification\n{FENCE}lean\n{it['gold_spec']}\n{FENCE}\n\n"
            f"## Candidate Lean 4 specification\n{FENCE}lean\n{it['cand_spec']}\n{FENCE}\n"
        )
        reqs.append(dict(
            req_id=f"dual__{it['id']}",
            item_id=it["id"],
            task_id=it["task_id"],
            domain=it["domain"],
            variant=it["variant"],
            y=it["y"],
            prompt=prompt,
        ))
    assert len(reqs) == 72
    rng = random.Random(SEED)
    rng.shuffle(reqs)
    return reqs


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    RES.mkdir(parents=True, exist_ok=True)
    reqs = build_queue()
    shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in reqs}
    out_path = RES / f"preds80_{model}.jsonl"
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
    print(f"[Exp80 {model}] {len(done)}/72 done, {len(todo)} remaining", flush=True)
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
            parsed, ok_p = parse_dual_json(raw)
            if meta.get("tool_used"):
                status = "tool_attempt"
            elif meta.get("error") == "timeout":
                status = "timeout"
            elif meta.get("rc") != 0 or meta.get("is_error") or not meta.get("pin_ok", True):
                status = "client_error"
            elif not ok_p or parsed is None:
                status = "malformed"
            else:
                status = "ok"
            last_status = status
            row = dict(
                utc=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
                req_id=rid,
                item_id=req["item_id"],
                task_id=req["task_id"],
                domain=req["domain"],
                variant=req["variant"],
                y=req["y"],
                model=model,
                attempt=att,
                status=status,
                p_valid=(parsed["p_valid"] if status == "ok" else None),
                defect_type=(parsed["defect_type"] if status == "ok" else None),
                witness_input=(parsed["witness_input"] if status == "ok" else None),
                witness_bug_body=(parsed["witness_bug_body"] if status == "ok" else None),
                reason=(parsed["reason"] if status == "ok" else ""),
                prompt_sha256=p_sha,
                raw=raw[:1500],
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
            if i % 12 == 0 or i == len(todo):
                print(f"[Exp80 {model}] progress {i}/{len(todo)} (new ok={ok_cnt})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=list(FRONTIER_MODELS))
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=360)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
