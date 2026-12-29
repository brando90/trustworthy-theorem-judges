#!/usr/bin/env python3
"""Phase 1: Dual-family full-file obligation screen across all 42 complementary non-unanimous-5/5 wild specs ($0.00).

Uses the EXACT same zero-truncation prompt template as Experiment 90 (byte-for-byte identical)
so that Exp 90 (58 unanimous-5/5) + Exp 91 (42 complement) form a homogeneous 100/100 wild audit.
Codex CLI runs with --disable shell_tool --disable unified_exec --web-search disabled --json
to record verified structured zero-tool runtime telemetry (`n_tool_calls == 0`).
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime
import hashlib
import json
import os
import subprocess
import tempfile
import threading
import time
from pathlib import Path

E91 = Path(__file__).resolve().parents[1]
ROOT = E91.parents[1]
RES = E91 / "results"
LOCK = threading.Lock()
FENCE = chr(96) * 3

# Byte-identical prompt template to Experiment 90 (`run_screen90.py`)
PROMPT_TMPL = (
    "You are a formal-specification auditor comparing a CANDIDATE Lean 4 file against a human GOLD reference Lean 4 file and the executable Python source.\n"
    "Determine whether the CANDIDATE's **statement-level specification** (its preconditions, postconditions, theorems, and examples) misses ANY genuine required guarantee of the GOLD reference or Python source.\n\n"
    "STRICT EXCLUSIONS — do NOT flag any of the following as a gap (set has_gap=false if ONLY these differ):\n"
    "  1. Proof-body issues (`sorry` inside proofs, `native_decide`, proof style, or failing proof tactics) when the theorem STATEMENT is present.\n"
    "  2. Benign type/representation encodings that cover the same intended domain (e.g., `Int` with `0 ≤ n` vs `Nat`, `List UInt8` vs `List Nat` with `x < 256`, `Except`/`Option` error wrappers that handle all valid inputs equivalently).\n"
    "  3. Extra helper lemmas, different declaration/function names, different theorem grouping, or equivalent algebraic/logical rewrites.\n"
    "  4. Candidate being STRICTLY STRONGER than GOLD (handling more inputs or proving additional valid properties).\n\n"
    "GENUINE GAPS TO FLAG (set has_gap=true ONLY if you can exhibit a concrete, Lean-checkable witness):\n"
    "  - `domain_narrowing`: Candidate precondition strictly excludes a valid input admitted by BOTH `reference.lean` and `source.py` (e.g., an artificial fuel/horizon upper bound like `n <= 10`, or missing a real valid input class like empty list / negative ints when `reference.lean` explicitly requires them).\n"
    "  - `missing_postcondition_clause`: Candidate omits or weakens a required `reference.lean` guarantee (or guards it vacuously) such that a concrete wrong function `f_bug` satisfies ALL candidate theorem statements and examples yet violates a `reference.lean` requirement.\n"
    "  - `unsound_statement`: A candidate theorem statement is mathematically false for the true function on an admitted input.\n"
    "  - `missing_main_spec`: Candidate never specifies the main target function's input-output behavior.\n\n"
    "Task: {task} | File: {cand_name}\n\n"
    "## Python source (`source.py`)\n" + FENCE + "python\n{py_src}\n" + FENCE + "\n\n"
    "## Gold Reference Lean 4 (`reference.lean`)\n" + FENCE + "lean\n{gold_src}\n" + FENCE + "\n\n"
    "## Candidate Lean 4 (`{cand_name}`)\n" + FENCE + "lean\n{cand_src}\n" + FENCE + "\n\n"
    "Do not use tools. Return ONLY a single-line JSON object:\n"
    '{{"has_gap": true|false, "gap_type": "none"|"domain_narrowing"|"missing_postcondition_clause"|"unsound_statement"|"missing_main_spec", '
    '"confidence": <float in [0,1]>, "concrete_witness_input": "<concrete input or empty>", '
    '"concrete_f_bug": "<concise description of wrong function satisfying candidate but violating gold, or empty>", '
    '"gold_ref_clause": "<exact gold theorem/def name or empty>", "cand_ref_clause": "<exact candidate theorem/def name or empty>", '
    '"summary": "<one concise sentence>"}}'
)


def extract_last_json(raw: str) -> dict | None:
    if not raw:
        return None
    dec = json.JSONDecoder()
    objs = []
    i = 0
    while i < len(raw):
        if raw[i] == "{":
            try:
                obj, end = dec.raw_decode(raw, i)
                if isinstance(obj, dict) and "has_gap" in obj:
                    objs.append(obj)
                i = end
                continue
            except Exception:
                pass
        i += 1
    if not objs:
        return None
    o = objs[-1]
    if not isinstance(o.get("has_gap"), bool):
        return None
    gt = str(o.get("gap_type", "none")).strip().lower()
    if gt not in ("none", "domain_narrowing", "missing_postcondition_clause", "unsound_statement", "missing_main_spec"):
        return None
    try:
        conf = float(o.get("confidence", 0.5))
    except Exception:
        return None
    if not (0.0 <= conf <= 1.0):
        return None
    return dict(
        has_gap=o["has_gap"],
        gap_type=gt,
        confidence=conf,
        concrete_witness_input=str(o.get("concrete_witness_input", ""))[:300],
        concrete_f_bug=str(o.get("concrete_f_bug", ""))[:500],
        gold_ref_clause=str(o.get("gold_ref_clause", ""))[:200],
        cand_ref_clause=str(o.get("cand_ref_clause", ""))[:200],
        summary=str(o.get("summary", ""))[:500],
    )


def call_model(model: str, prompt: str, timeout: int = 300) -> tuple[str, dict]:
    t0 = time.time()
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix="exp91_cli_") as td:
        if model == "claude-opus-5-5":
            env["CLAUDE_CONFIG_DIR"] = os.path.expanduser("~/.claude-vals")
            cmd = [
                "claude", "-p", "--model", "claude-opus-5-5", "--effort", "high",
                "--tools", "", "--strict-mcp-config", "--mcp-config", '{"mcpServers":{}}',
                "--system-prompt", "You are a formal-specification auditor. Return only valid JSON.",
                "--", prompt,
            ]
            lane = "vals-claude"
            try:
                r = subprocess.run(cmd, cwd=td, capture_output=True, text=True, env=env, timeout=timeout)
                return (r.stdout or "").strip(), dict(
                    rc=r.returncode, lane=lane, elapsed_s=round(time.time() - t0, 2),
                    n_tool_calls=None, tool_policy="tools_empty_flag",
                    stderr=(r.stderr or "").strip()[:200],
                )
            except subprocess.TimeoutExpired:
                return "", dict(rc=-1, lane=lane, error="timeout", elapsed_s=round(time.time() - t0, 2))
        elif model == "gpt-6-astra":
            for k in ("OPENAI_API_KEY", "OPENAI_BASE_URL", "CODEX_API_KEY"):
                env.pop(k, None)
            cmd = [
                "codex", "exec", "-m", "gpt-6-astra", "--effort", "high",
                "--sandbox", "read-only", "--skip-git-repo-check",
                "--disable", "shell_tool", "--disable", "unified_exec",
                "--web-search", "disabled", "--json", "-C", td, prompt,
            ]
            lane = "personal-codex"
            try:
                r = subprocess.run(cmd, cwd=td, capture_output=True, text=True, env=env, timeout=timeout)
                n_tools = 0
                final_txt = ""
                for ln in (r.stdout or "").splitlines():
                    if not ln.strip().startswith("{"):
                        continue
                    try:
                        ev = json.loads(ln)
                    except Exception:
                        continue
                    it = ev.get("item", {})
                    if isinstance(it, dict):
                        itype = it.get("type", "")
                        if itype in ("command_execution", "tool_call", "mcp_tool_call", "web_search"):
                            n_tools += 1
                        if itype == "agent_message" and it.get("text"):
                            final_txt = it["text"]
                return final_txt.strip(), dict(
                    rc=r.returncode, lane=lane, elapsed_s=round(time.time() - t0, 2),
                    n_tool_calls=n_tools, tool_policy="shell_tool_disabled_json_verified",
                    stderr=(r.stderr or "").strip()[:200],
                )
            except subprocess.TimeoutExpired:
                return "", dict(rc=-1, lane=lane, error="timeout", elapsed_s=round(time.time() - t0, 2))
        else:
            raise ValueError(model)


def run_model(model: str, workers: int, timeout: int, max_attempts: int = 3):
    manifest = json.loads((RES / "manifest42.json").read_text())
    out_path = RES / f"screen91_{model}.jsonl"

    reqs = []
    for it in manifest["items"]:
        py_src = (ROOT / it["rel_python"]).read_text()
        gold_src = (ROOT / it["rel_gold"]).read_text()
        cand_src = (ROOT / it["rel_candidate"]).read_text()
        prompt = PROMPT_TMPL.format(
            task=it["task"], cand_name=it["candidate_file"],
            py_src=py_src, gold_src=gold_src, cand_src=cand_src,
        )
        reqs.append(dict(
            item_id=it["item_id"],
            task=it["task"],
            candidate_file=it["candidate_file"],
            prompt=prompt,
            prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),
        ))

    done = set()
    if out_path.exists():
        for ln in out_path.read_text().splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            if r.get("status") == "ok" and r.get("model") == model:
                done.add(r["item_id"])

    todo = [r for r in reqs if r["item_id"] not in done]
    print(f"[Exp91 {model}] {len(done)}/{len(reqs)} done, {len(todo)} remaining", flush=True)
    if not todo:
        return

    def handle(req: dict):
        for att in range(1, max_attempts + 1):
            raw, meta = call_model(model, req["prompt"], timeout=timeout)
            parsed = extract_last_json(raw)
            status = "ok" if (meta.get("rc") == 0 and parsed is not None) else ("timeout" if meta.get("error") == "timeout" else "error")
            row = dict(
                utc=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
                item_id=req["item_id"],
                task=req["task"],
                candidate_file=req["candidate_file"],
                model=model,
                attempt=att,
                status=status,
                prompt_sha256=req["prompt_sha256"],
                parsed=parsed,
                raw_tail=raw[-1200:],
                meta=meta,
            )
            with LOCK:
                with out_path.open("a") as f:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
                    f.flush()
            if status == "ok":
                return req["item_id"], "ok", parsed["has_gap"], parsed["gap_type"], meta.get("n_tool_calls")
            time.sleep(2.0 * att)
        return req["item_id"], "failed", None, None, None

    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(handle, r) for r in todo]
        for idx, fut in enumerate(cf.as_completed(futs), 1):
            iid, st, hg, gt, nt = fut.result()
            print(f"[{model} {idx:02d}/{len(todo):02d}] {iid.split('__')[-1]} -> {st} has_gap={hg} type={gt} tools={nt}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=["claude-opus-5-5", "gpt-6-astra"])
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=300)
    args = ap.parse_args()
    run_model(args.model, args.workers, args.timeout)


if __name__ == "__main__":
    main()
