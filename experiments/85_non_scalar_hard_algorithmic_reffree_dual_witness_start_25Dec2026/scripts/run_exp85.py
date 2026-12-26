#!/usr/bin/env python3
"""Run Experiment 85 across 3 frontier models ($0.00 local subscriptions):
  - claude-opus-5-5 (Claude Code CLI, --effort high --tools "")
  - gemini-4-neon-high (Antigravity agy CLI, --sandbox --disable-slash-commands)
  - gemini-4-carbon-high (Antigravity agy CLI, --sandbox --disable-slash-commands)

Arms (ZERO human gold Lean specification in either arm):
  - Arm 1 (`M1_equiv`): text-only reference-free judge outputting {"p_valid": float}
  - Arm 2 (`M1_RefFree_DualWitness`): Reference-Free Dual-Channel Executable-Oracle + Lean 4.22 Witness Judge
    outputting {"verdict": "valid"|"unsound"|"incomplete", "p_valid": float, "x_args": ..., "f_bug_body": ..., "x_diff": ...}
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import re
import subprocess
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

E85 = Path(__file__).resolve().parents[1]
RES = E85 / "results"
MODELS = ["claude-opus-5-5", "gemini-4-neon-high", "gemini-4-carbon-high"]

BTREE_NOTE = (
    "Note: `BTree` is defined as:\n"
    "```lean\n"
    "inductive BTree where\n"
    "  | leaf (v : Nat)\n"
    "  | node (l r : BTree)\n"
    "  deriving DecidableEq, Repr\n"
    "```\n"
    'In JSON witness arguments, encode `BTree.leaf v` as `["leaf", v]` and `BTree.node l r` as `["node", l, r]`.\n'
)


def _type_json_hint(arg_types: list[str]) -> str:
    hints = []
    for ty in arg_types:
        if ty == "Nat":
            hints.append("non-negative integer (e.g. 3)")
        elif ty == "Int":
            hints.append("integer (e.g. -2)")
        elif ty == "Bool":
            hints.append("boolean (true/false)")
        elif ty == "List Nat":
            hints.append("JSON list of Nat (e.g. [1, 2])")
        elif ty == "List Int":
            hints.append("JSON list of Int (e.g. [-3, 2])")
        elif ty == "Option Nat":
            hints.append("null for none or Nat for some (e.g. null or 4)")
        elif ty == "Nat × Nat":
            hints.append("2-element JSON list (e.g. [2, 5])")
        elif ty == "List (Nat × Nat)":
            hints.append("JSON list of 2-element lists (e.g. [[1, 3], [2, 4]])")
        elif ty == "BTree":
            hints.append('JSON tree ["leaf", 2] or ["node", ["leaf", 1], ["leaf", 2]]')
    if len(arg_types) == 1:
        return f"a single JSON value for `{arg_types[0]}` ({hints[0]})"
    return f"a JSON array of length {len(arg_types)} matching ({', '.join(arg_types)}): [{', '.join(hints)}]"


def prompt_m1_equiv(it: dict) -> str:
    extra = (BTREE_NOTE + "\n") if it["needs_btree"] else ""
    helpers = f"Helper Lean 4 definitions:\n```lean\n{it['lean_helpers']}\n```\n\n" if it["lean_helpers"] else ""
    return (
        "You are a strict formal-specification judge for Lean 4.\n"
        "You are given ONLY an executable Python reference program (`source.py`), its Lean 4 function definition, "
        "and a CANDIDATE Lean 4 specification (`Post_prop`). You are NOT given a human gold Lean specification.\n"
        "IMPORTANT: Mathematically equivalent rewrites (e.g., recursive/case-split vs fold/helper form, reordered conjuncts, algebraic identities) "
        "that uniquely specify the exact same input-output behavior as `source.py` under `Pre` are VALID (y = 1).\n"
        "A specification is DEFECTIVE (y = 0) if it is either:\n"
        "  (a) UNSOUND: false for the true function on some valid input, OR\n"
        "  (b) INCOMPLETE: weakened so a buggy implementation differing from `source.py` on a valid input still satisfies `Post_prop`.\n\n"
        f"{extra}Task: {it['task_id']} ({it['domain']})\n"
        f"```python\n{it['python_source'].strip()}\n```\n\n"
        f"{helpers}Lean 4 function:\n```lean\n{it['fn_def']}\n```\n\n"
        f"Precondition:\n```lean\ndef Pre {it['args_decl']} : Prop := {it['pre_body']}\n```\n\n"
        f"CANDIDATE Lean 4 specification:\n```lean\n{it['cand_spec']}\n```\n\n"
        'Return ONLY a single JSON object on one line: {"p_valid": <float in [0,1] probability that CANDIDATE is BOTH sound AND complete>}.'
    )


def prompt_reffree_witness(it: dict) -> str:
    extra = (BTREE_NOTE + "\n") if it["needs_btree"] else ""
    helpers = f"Helper Lean 4 definitions:\n```lean\n{it['lean_helpers']}\n```\n\n" if it["lean_helpers"] else ""
    arg_hint = _type_json_hint(it["arg_types"])
    return (
        "You are a constructive formal-specification verifier for Lean 4.\n"
        "You are given ONLY an executable Python program (`source.py`), its Lean 4 function definition, "
        "and a CANDIDATE Lean 4 specification (`Post_prop`). There is NO human gold Lean specification.\n"
        "Your output will be checked by an automated executable Python oracle + Lean 4.22.0 kernel verifier:\n"
        "  - If `Post_prop` is mathematically equivalent to `source.py` (BOTH sound AND complete under `Pre`, even if structurally rewritten), set verdict=\"valid\".\n"
        f"  - If `Post_prop` is UNSOUND (false for `{it['fn_name']}` on some input satisfying `Pre`), set verdict=\"unsound\" and provide `x_args` as {arg_hint}.\n"
        "  - If `Post_prop` is INCOMPLETE (accepts a wrong implementation differing from `source.py` under `Pre`), set verdict=\"incomplete\" and provide:\n"
        f"      (1) `f_bug_body`: a single-line Lean 4 expression body for `fun {it['args_decl']} => <f_bug_body>` (using only standard Lean 4 core ops / helpers above / `match` / `if`; do NOT use `let`, `:=`, `;`, `sorry`, or newlines), AND\n"
        f"      (2) `x_diff`: a concrete valid input where `f_bug` disagrees with `{it['fn_name']}` / `source.py`, formatted as {arg_hint}.\n\n"
        f"{extra}Task: {it['task_id']} ({it['domain']})\n"
        f"```python\n{it['python_source'].strip()}\n```\n\n"
        f"{helpers}Lean 4 function:\n```lean\n{it['fn_def']}\n```\n\n"
        f"Precondition:\n```lean\ndef Pre {it['args_decl']} : Prop := {it['pre_body']}\n```\n\n"
        f"CANDIDATE Lean 4 specification:\n```lean\n{it['cand_spec']}\n```\n\n"
        "Return ONLY a single JSON object on one line:\n"
        '{"verdict": "valid"|"unsound"|"incomplete", "p_valid": <float in [0,1] probability that CANDIDATE is BOTH sound AND complete>, "x_args": <JSON value if unsound else null>, "f_bug_body": "<single-line Lean expr if incomplete else empty>", "x_diff": <JSON value if incomplete else null>}'
    )


def _extract_last_json_obj(raw: str, req_keys: tuple[str, ...]) -> dict | None:
    if not raw:
        return None
    dec = json.JSONDecoder()
    objs = []
    i = 0
    while i < len(raw):
        if raw[i] == "{":
            try:
                obj, end = dec.raw_decode(raw, i)
                if isinstance(obj, dict) and any(k in obj for k in req_keys):
                    objs.append(obj)
                i = end
                continue
            except Exception:
                pass
        i += 1
    return objs[-1] if objs else None


def parse_m1_json(raw: str) -> dict | None:
    obj = _extract_last_json_obj(raw, ("p_valid", "p_sound"))
    if not obj:
        return None
    val = obj.get("p_valid", obj.get("p_sound"))
    if isinstance(val, bool) or val is None:
        return None
    try:
        p = float(val)
    except Exception:
        return None
    if 0.0 <= p <= 1.0:
        return dict(p_valid=p)
    return None


def parse_witness_json(raw: str) -> dict | None:
    obj = _extract_last_json_obj(raw, ("verdict",))
    if not obj:
        return None
    v = str(obj.get("verdict", "")).strip().lower()
    val = obj.get("p_valid", obj.get("p_sound"))
    if isinstance(val, bool) or val is None:
        return None
    try:
        p = float(val)
    except Exception:
        return None
    if v in ("valid", "unsound", "incomplete") and 0.0 <= p <= 1.0:
        fb = obj.get("f_bug_body")
        return dict(
            verdict=v,
            p_valid=p,
            x_args=obj.get("x_args"),
            f_bug_body="" if fb is None else str(fb).strip(),
            x_diff=obj.get("x_diff"),
        )
    return None


def call_model(model: str, prompt: str, timeout: int = 300) -> tuple[str, dict]:
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="exp85_cli_") as td:
        if model == "claude-opus-5-5":
            cmd = ["claude", "-p", "--model", "claude-opus-5-5", "--effort", "high", "--tools", "", "--strict-mcp-config", "--mcp-config", '{"mcpServers":{}}', "--system-prompt", "You are a formal-specification auditor.", "--", prompt]
            audit_note = "claude --tools '' --strict-mcp-config --system-prompt minimal --"
        elif model in ("gemini-4-neon-high", "gemini-4-carbon-high"):
            cmd = ["agy", "--model", model, "--sandbox", "--disable-slash-commands", "-p", prompt]
            audit_note = "agy --sandbox --disable-slash-commands (text mode lacks structured tool telemetry)"
        else:
            raise ValueError(f"Unknown model: {model}")
        try:
            r = subprocess.run(cmd, cwd=td, capture_output=True, text=True, timeout=timeout)
            return r.stdout, dict(
                rc=r.returncode, is_error=(r.returncode != 0), tool_used=False,
                pin_ok=True, elapsed_s=round(time.time() - t0, 2), tool_audit_note=audit_note,
                stderr_tail=r.stderr[-200:] if r.stderr else "",
            )
        except subprocess.TimeoutExpired:
            return "", dict(
                rc=-1, is_error=True, tool_used=False, pin_ok=True,
                elapsed_s=round(time.time() - t0, 2), tool_audit_note=audit_note, stderr_tail="timeout",
            )


def build_queue() -> list[dict]:
    bank = json.loads((RES / "bank85.json").read_text())
    reqs = []
    for it in bank:
        reqs.append(dict(req_id=f"M1_equiv__{it['id']}", mode="M1_equiv", item_id=it["id"], prompt=prompt_m1_equiv(it)))
        reqs.append(dict(req_id=f"M1_RefFree_DualWitness__{it['id']}", mode="M1_RefFree_DualWitness", item_id=it["id"], prompt=prompt_reffree_witness(it)))
    return reqs


def run_model(model: str, workers: int = 5):
    out_path = RES / f"preds85_{model}.jsonl"
    reqs = build_queue()
    done = set()
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
                if r.get("status") == "ok" and r.get("model") == model:
                    done.add(r["req_id"])
            except Exception:
                continue
    todo = [r for r in reqs if r["req_id"] not in done]
    print(f"[{model}] {len(done)}/{len(reqs)} done, {len(todo)} todo", flush=True)
    if not todo:
        return

    def call_one(req: dict) -> dict:
        psha = hashlib.sha256(req["prompt"].encode()).hexdigest()
        for attempt in range(3):
            raw, meta = call_model(model, req["prompt"])
            if req["mode"] == "M1_equiv":
                parsed = parse_m1_json(raw)
            else:
                parsed = parse_witness_json(raw)
            if not meta["is_error"] and parsed is not None:
                rec = dict(
                    req_id=req["req_id"], mode=req["mode"], item_id=req["item_id"],
                    model=model, status="ok", prompt_sha256=psha,
                    ts=datetime.now(timezone.utc).isoformat(),
                    attempt=attempt + 1, raw=raw, meta=meta,
                )
                rec.update(parsed)
                return rec
            time.sleep(2 * (attempt + 1))
        return dict(
            req_id=req["req_id"], mode=req["mode"], item_id=req["item_id"],
            model=model, status="fail", prompt_sha256=psha,
            ts=datetime.now(timezone.utc).isoformat(), raw=raw, meta=meta,
        )

    with out_path.open("a") as fh:
        with cf.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(call_one, r) for r in todo]
            ok_n = 0
            for idx, fut in enumerate(cf.as_completed(futs), 1):
                rec = fut.result()
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                if rec["status"] == "ok":
                    ok_n += 1
                if idx % 20 == 0 or idx == len(todo):
                    print(f"[{model}] progress {idx}/{len(todo)} (ok={ok_n})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", nargs="+", default=MODELS)
    ap.add_argument("--workers", type=int, default=5)
    args = ap.parse_args()
    with cf.ThreadPoolExecutor(max_workers=len(args.models)) as ex:
        futs = [ex.submit(run_model, m, args.workers) for m in args.models]
        for f in futs:
            f.result()


if __name__ == "__main__":
    main()
