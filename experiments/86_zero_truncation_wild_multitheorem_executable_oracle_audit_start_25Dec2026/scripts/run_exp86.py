#!/usr/bin/env python3
"""Run Experiment 86 across 3 frontier models ($0.00 local subscriptions):
  - claude-opus-5-5 (Claude Code CLI, --effort high --tools "")
  - gemini-4-neon-high (Antigravity agy CLI, --sandbox --disable-slash-commands)
  - gemini-4-carbon-high (Antigravity agy CLI, --sandbox --disable-slash-commands)

ZERO human gold Lean spec, ZERO theorem-signature truncation (100% of all theorems visible).
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import subprocess
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

E86 = Path(__file__).resolve().parents[1]
RES = E86 / "results"
MODELS = ["claude-opus-5-5", "gemini-4-neon-high", "gemini-4-carbon-high"]


def prompt_wild86(it: dict) -> str:
    return (
        "You are a strict formal-specification coverage (FSC) judge and constructive witness auditor for Lean 4.\n"
        "You are given the complete executable Python reference program (`source.py`) and the COMPLETE, UNTRUNCATED "
        "Lean 4 specification signatures (all `def`/`structure`/`inductive`/`theorem`/`lemma` statements; proof bodies omitted "
        "because human FSC evaluates theorem STATEMENTS only and ignores proofs). You are NOT given a human gold Lean specification.\n\n"
        "Human FSC rating rubric (0-5, statements only):\n"
        "  5: all intended guarantees of source.py covered\n"
        "  4: mostly covered with 1-2 minor gaps\n"
        "  3: partial coverage with an important gap\n"
        "  2: weak coverage (< half covered)\n"
        "  1: no real coverage, only weak relevant theorems\n"
        "  0: vacuous/broken (e.g. `: True` or missing specification)\n\n"
        "Your tasks:\n"
        "  1. Output a 6-category ordinal probability distribution `probs` = [p0, p1, p2, p3, p4, p5] summing to 1.0.\n"
        "  2. Set `verdict` to \"adequate\" (if statements cleanly cover source.py) or \"defective\" (if statements have a concrete unsoundness or major incompleteness gap).\n"
        "  3. If `verdict` == \"defective\", provide:\n"
        "       - `cited_symbol`: exact Lean theorem/def name from the specification below (or \"\" if missing),\n"
        "       - `x_args`: JSON list of concrete literal positional arguments to pass to the main function in `source.py` (satisfying its precondition if any),\n"
        "       - `f_bug_py`: a clean self-contained Python function `def f_bug(...): ...` (no imports, no file/network calls) that disagrees with `source.py` on `x_args` while still satisfying the candidate Lean specification's stated properties (or demonstrating the gap).\n\n"
        f"Artifact ({it['n_theorems']} theorems, 0 omitted):\n"
        f"```python\n{it['python_source'].strip()}\n```\n\n"
        f"Complete Untruncated Lean 4 Specification Signatures:\n```lean\n{it['lean_signatures']}\n```\n\n"
        "Return ONLY a single JSON object on one line:\n"
        '{"probs": [p0, p1, p2, p3, p4, p5], "verdict": "adequate"|"defective", "cited_symbol": "<name or empty>", "x_args": <JSON list or null>, "f_bug_py": "<python def or empty>"}'
    )


def _extract_last_json_obj(raw: str) -> dict | None:
    if not raw:
        return None
    dec = json.JSONDecoder()
    objs = []
    i = 0
    while i < len(raw):
        if raw[i] == "{":
            try:
                obj, end = dec.raw_decode(raw, i)
                if isinstance(obj, dict):
                    objs.append(obj)
                i = end
                continue
            except Exception:
                pass
        i += 1
    return objs[-1] if objs else None


def parse_wild_json(raw: str) -> dict | None:
    obj = _extract_last_json_obj(raw)
    if not obj:
        return None
    probs = obj.get("probs")
    if not isinstance(probs, list) or len(probs) != 6:
        return None
    try:
        ps = [float(x) for x in probs]
    except Exception:
        return None
    if any(x < 0.0 or x > 1.0 for x in ps) or sum(ps) <= 0.0:
        return None
    s = sum(ps)
    ps = [x / s for x in ps]
    v = str(obj.get("verdict", "")).strip().lower()
    if v not in ("adequate", "defective"):
        return None
    return dict(
        probs=ps,
        verdict=v,
        cited_symbol="" if obj.get("cited_symbol") is None else str(obj.get("cited_symbol")).strip(),
        x_args=obj.get("x_args"),
        f_bug_py="" if obj.get("f_bug_py") is None else str(obj.get("f_bug_py")).strip(),
    )


def call_model(model: str, prompt: str, timeout: int = 300) -> tuple[str, dict]:
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="exp86_cli_") as td:
        if model == "claude-opus-5-5":
            cmd = ["claude", "-p", "--model", "claude-opus-5-5", "--effort", "high", "--tools", "", "--system-prompt", "You are a formal-specification auditor.", "--", prompt]
            audit_note = "claude --tools '' --system-prompt minimal --"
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


def run_model(model: str, workers: int = 4):
    slice40 = json.loads((RES / "wild_slice40.json").read_text())
    out_path = RES / f"preds86_{model}.jsonl"
    done = set()
    if out_path.exists():
        for ln in out_path.read_text().splitlines():
            if ln.strip():
                try:
                    r = json.loads(ln)
                    if r.get("status") == "ok" and r.get("model") == model:
                        done.add(r["item_id"])
                except Exception:
                    continue
    todo = [it for it in slice40 if it["item_id"] not in done]
    print(f"[{model}] {len(done)}/{len(slice40)} done, {len(todo)} todo", flush=True)
    if not todo:
        return

    def call_one(it: dict) -> dict:
        prompt = prompt_wild86(it)
        psha = hashlib.sha256(prompt.encode()).hexdigest()
        for attempt in range(3):
            raw, meta = call_model(model, prompt)
            parsed = parse_wild_json(raw)
            if not meta["is_error"] and parsed is not None:
                rec = dict(
                    item_id=it["item_id"], task=it["task"], model=model, status="ok",
                    prompt_sha256=psha, ts=datetime.now(timezone.utc).isoformat(),
                    attempt=attempt + 1, raw=raw, meta=meta,
                )
                rec.update(parsed)
                return rec
            time.sleep(2 * (attempt + 1))
        return dict(
            item_id=it["item_id"], task=it["task"], model=model, status="fail",
            prompt_sha256=psha, ts=datetime.now(timezone.utc).isoformat(), raw=raw, meta=meta,
        )

    with out_path.open("a") as fh:
        with cf.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(call_one, it) for it in todo]
            ok_n = 0
            for idx, fut in enumerate(cf.as_completed(futs), 1):
                rec = fut.result()
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                if rec["status"] == "ok":
                    ok_n += 1
                if idx % 10 == 0 or idx == len(todo):
                    print(f"[{model}] progress {idx}/{len(todo)} (ok={ok_n})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", nargs="+", default=MODELS)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()
    with cf.ThreadPoolExecutor(max_workers=len(args.models)) as ex:
        futs = [ex.submit(run_model, m, args.workers) for m in args.models]
        for f in futs:
            f.result()


if __name__ == "__main__":
    main()
