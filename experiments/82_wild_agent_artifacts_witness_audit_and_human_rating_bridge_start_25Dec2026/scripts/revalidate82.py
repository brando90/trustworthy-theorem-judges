#!/usr/bin/env python3
"""Experiment 82 Amendment 02: deterministic full-artifact revalidation (post-run sensitivity analysis).

Cells (defined prospectively in AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md):
  C1  Full-untruncated structural recompute on all 32 slice artifacts vs slice-recorded features.
  C2  Exact truncated-input reconstruction (run_exp82.py rule) vs full text; theorem denominators;
      structural-defect visibility (head/middle/tail); checks recorded 29/32 and 313/830 claims.
  C3  Safe literal parsing of every saved py_test_expr (ast.literal_eval only; never eval/exec).
  C4  Precondition + oracle checks on trusted repo source.py only, in an isolated subprocess
      (-I isolated mode, socket blocked, rlimits, scrubbed env, timeout, recorded exit status).
      Model-generated code is NEVER executed; executable certificates remain UNRESOLVED.
  C5  Property/theorem symbol-presence checks against full and truncated Lean text
      (symbol presence only; not Lean kernel verification).
  C6  H82a/H82b sensitivity: S0 exact reproduction of analyze82.py, S1 full-text structural
      substitution, S2 witness-status bounds (Bound LO structural-only vs Bound HI amended proxy).

Usage:
  python3 scripts/revalidate82.py                      # compute + write C1-C6 receipts
  python3 scripts/revalidate82.py --skip-oracle        # dev only: skip C4 subprocess runs
  python3 scripts/revalidate82.py --check-reproduction # recompute and compare payload hashes

Public-hygiene: receipts contain repo-relative paths only, no session IDs, no account
details (prediction meta reduced to rc/is_error/tool_used/pin_ok/version/observed), no
rater-level rows (aggregate mean_human only), no credentials, no sealed data.
"""
from __future__ import annotations

import argparse
import ast
import concurrent.futures as cf
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
from scipy.stats import fisher_exact

E82 = Path(__file__).resolve().parents[1]
ROOT = E82.parents[1]
RES = E82 / "results"
MAIN_TASK = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
CAMPAIGN = ROOT / "experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026"
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
SEED = 2026122582
B_PERM = 50000
TRUNC_LIMIT = 14000
TRUNC_HEAD = 12000
TRUNC_TAIL = 2000
TRUNC_MARKER = "\n-- [TRUNCATED MIDDLE]\n"
ORACLE_TIMEOUT_S = 90
ORACLE_CPU_S = 60
NETWORK_MODULES = {"socket", "urllib", "http", "requests", "ftplib", "smtplib", "telnetlib", "ssl", "xmlrpc", "aiohttp"}


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rel(p: Path) -> str:
    return str(p.relative_to(ROOT))


def sanitise(text: str, tmpdir: str) -> str:
    """Remove local absolute paths and memory addresses from text stored in public receipts."""
    text = text.replace(str(ROOT), "<repo>").replace(tmpdir, "<tmp>")
    text = re.sub(r"0x[0-9a-fA-F]+", "0x<addr>", text)
    text = re.sub(r"/Users/[^\s'\"]+", "<local-path>", text)
    return text


# ---------------------------------------------------------------------------
# Exact copies of the landed Stage A audit semantics (scripts/stageA_audit82.py)
# ---------------------------------------------------------------------------

def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return s


def audit_lean_text(txt: str) -> dict:
    clean = strip_comments(txt)
    thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    defs = re.findall(r"^\s*(?:def|abbrev|noncomputable\s+def)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    has_sorry = bool(re.search(r"\b(?:sorry|admit)\b", clean))
    has_axiom = bool(re.search(r"^\s*axiom\s+", clean, flags=re.M))
    has_native = bool(re.search(r"\b(?:native_decide|ofReduceBool)\b", clean))
    vacuous_true = len(re.findall(r"(?:theorem|lemma)\s+[A-Za-z0-9_']+[^{:]*:\s*(?:∀[^,]*,\s*)?True\b", clean))
    return dict(
        n_lines=len(txt.splitlines()),
        n_chars=len(txt),
        n_theorems=len(thms),
        n_defs=len(defs),
        has_sorry=has_sorry,
        has_axiom=has_axiom,
        has_native_decide=has_native,
        vacuous_true_thms=vacuous_true,
    )


def declared_symbols(txt: str) -> list[str]:
    clean = strip_comments(txt)
    thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    defs = re.findall(r"^\s*(?:def|abbrev|noncomputable\s+def)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    return sorted(set(thms) | set(defs))


def truncate_as_prompt(lean_src: str) -> str:
    """Exact copy of the run_exp82.py make_prompt truncation rule."""
    if len(lean_src) > TRUNC_LIMIT:
        lean_src = lean_src[:TRUNC_HEAD] + TRUNC_MARKER + lean_src[-TRUNC_TAIL:]
    return lean_src


def theorem_header_spans(txt: str) -> list[tuple[int, str]]:
    """(start_offset, name) of theorem/lemma headers in the RAW text (positions refer to raw text)."""
    out = []
    for m in re.finditer(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", txt, flags=re.M):
        out.append((m.start(), m.group(1)))
    return out


def structural_marker_spans(txt: str) -> list[tuple[int, str]]:
    """(start_offset, kind) of structural-defect markers in the RAW text."""
    out = []
    for m in re.finditer(r"\b(?:sorry|admit)\b", txt):
        out.append((m.start(), "sorry_or_admit"))
    for m in re.finditer(r"^\s*axiom\s+", txt, flags=re.M):
        out.append((m.start(), "axiom"))
    for m in re.finditer(r"(?:theorem|lemma)\s+[A-Za-z0-9_']+[^{:]*:\s*(?:∀[^,]*,\s*)?True\b", txt):
        out.append((m.start(), "vacuous_true"))
    return sorted(out)


# ---------------------------------------------------------------------------
# Exact copies of the landed analysis semantics (scripts/analyze82.py)
# ---------------------------------------------------------------------------

def holm(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = np.argsort(pvals)
    adj = [0.0] * m
    cur = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[idx])
        cur = max(cur, val)
        adj[idx] = cur
    return adj


def perm_diff_p(flagged_vals: np.ndarray, unflagged_vals: np.ndarray, seed: int) -> float:
    if len(flagged_vals) == 0 or len(unflagged_vals) == 0:
        return 1.0
    obs = float(flagged_vals.mean() - unflagged_vals.mean())
    all_v = np.concatenate([flagged_vals, unflagged_vals])
    n1 = len(flagged_vals)
    rng = np.random.default_rng(seed)
    cnt = 0
    for _ in range(B_PERM):
        perm = rng.permutation(all_v)
        if float(perm[:n1].mean() - perm[n1:].mean()) <= obs + 1e-12:
            cnt += 1
    return float((cnt + 1) / (B_PERM + 1))


def has_valid_python_witness(rec: dict, pred: dict) -> bool:
    """Exact copy of analyze82.py: structural defect OR valid literal py_test_expr + non-empty prop."""
    if pred["verdict"] != "defective":
        return False
    if pred["defect_type"] == "structural" and (rec["has_sorry"] or rec["has_axiom"] or rec["vacuous_true_thms"] > 0):
        return True
    if pred["missing_or_wrong_prop"] and pred["py_test_expr"]:
        try:
            ast.literal_eval(pred["py_test_expr"])
            return True
        except Exception:
            return False
    return False


# ---------------------------------------------------------------------------
# C4: static source.py analysis + isolated oracle runner
# ---------------------------------------------------------------------------

RUNNER_SRC = r'''
import ast, json, resource, socket, sys

def _blocked(*a, **k):
    raise RuntimeError("network disabled")

socket.socket = _blocked
socket.create_connection = _blocked
socket.socketpair = _blocked

spec = json.loads(open(sys.argv[1]).read())
try:
    cpu_s = int(spec.get("cpu_s", 60))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu_s, cpu_s))
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024 * 1024, 512 * 1024 * 1024))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
except Exception:
    pass

out = {"status": "UNRESOLVED", "pre": None, "pre_error": None, "main": None, "main_error": None}
try:
    src = open(spec["source_path"]).read()
    ns = {"__name__": "__oracle__"}
    exec(compile(src, spec["source_path"], "exec"), ns)
    args = ast.literal_eval(spec["expr"])
    if not isinstance(args, tuple):
        args = (args,)
    pre = ns.get(spec["pre_name"]) if spec["pre_name"] else None
    fn = ns.get(spec["main_name"])
    if fn is None:
        out["status"] = "UNRESOLVED_MAIN_MISSING"
    else:
        if pre is not None:
            try:
                out["pre"] = bool(pre(*args))
            except Exception as e:
                out["pre_error"] = f"{type(e).__name__}: {e}"[:200]
                out["status"] = "PRE_ERROR"
        if out["status"] == "UNRESOLVED":
            if out["pre"] is False:
                out["status"] = "PRECONDITION_VIOLATION"
            elif out["pre_error"] is not None:
                pass
            else:
                try:
                    val = fn(*args)
                    out["main"] = repr(val)[:400]
                    out["status"] = "ORACLE_RECORDED"
                except Exception as e:
                    out["main_error"] = f"{type(e).__name__}: {e}"[:300]
                    out["status"] = "ORACLE_RAISED"
except Exception as e:
    out["status"] = "RUNNER_ERROR"
    out["main_error"] = f"{type(e).__name__}: {e}"[:300]
sys.stdout.write(json.dumps(out, sort_keys=True))
'''


def positional_arity(fn_def: ast.FunctionDef) -> tuple[int, int, bool]:
    """(required, total, has_vararg) for positional parameters."""
    args = fn_def.args
    pos = list(args.posonlyargs) + list(args.args)
    n_total = len(pos)
    n_required = n_total - len(args.defaults)
    return n_required, n_total, args.vararg is not None


def arity_accepts(fn_def: ast.FunctionDef, n_args: int) -> bool:
    req, tot, vararg = positional_arity(fn_def)
    if vararg:
        return n_args >= req
    return req <= n_args <= tot


def analyze_source(path: Path) -> dict:
    """Static analysis of a trusted repo source.py. Returns main/pre candidates and safety flags."""
    src = path.read_text()
    tree = ast.parse(src)
    imports = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for a in n.names:
                imports.add(a.name.split(".")[0])
        elif isinstance(n, ast.ImportFrom) and n.module:
            imports.add(n.module.split(".")[0])
    net = sorted(imports & NETWORK_MODULES)
    top_defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    # Main function(s): Name arguments of check(...) inside the __main__ block (deterministic rule).
    main_names: list[str] = []
    for n in tree.body:
        if isinstance(n, ast.If) and isinstance(n.test, ast.Compare):
            t = n.test
            if (isinstance(t.left, ast.Name) and t.left.id == "__name__"):
                for stmt in ast.walk(n):
                    if (isinstance(stmt, ast.Call) and isinstance(stmt.func, ast.Name)
                            and stmt.func.id == "check"):
                        for a in stmt.args:
                            if isinstance(a, ast.Name):
                                main_names.append(a.id)
    main_names = sorted(set(main_names))
    pre_names = sorted(nm for nm in top_defs if nm == "pre" or nm.startswith("pre_"))
    return {
        "sha256": hashlib.sha256(src.encode()).hexdigest(),
        "imports": sorted(imports),
        "network_imports": net,
        "top_level_defs": sorted(top_defs),
        "main_names": main_names,
        "pre_names": pre_names,
        "defs": {nm: top_defs[nm] for nm in top_defs},
    }


def run_oracle(spec: dict, tmpdir: str) -> dict:
    """Run one isolated oracle subprocess. spec has source_path/expr/main_name/pre_name."""
    runner = Path(tmpdir) / "oracle_runner.py"
    if not runner.exists():
        runner.write_text(RUNNER_SRC)
    spec_path = Path(tmpdir) / f"spec_{abs(hash(json.dumps(spec, sort_keys=True)))}.json"
    spec_path.write_text(json.dumps(spec))
    env = {"PATH": "/usr/bin:/bin:/usr/local/bin", "HOME": tmpdir, "TMPDIR": tmpdir, "PYTHONHASHSEED": "0"}
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [sys.executable, "-I", str(runner), str(spec_path)],
            capture_output=True, text=True, timeout=ORACLE_TIMEOUT_S, cwd=tmpdir, env=env,
        )
        duration_ms = round((time.monotonic() - t0) * 1000, 1)
        try:
            out = json.loads(proc.stdout.strip().splitlines()[-1]) if proc.stdout.strip() else {}
        except Exception:
            out = {}
        status = out.get("status", "UNRESOLVED_NO_OUTPUT")
        if not out and proc.returncode != 0:
            status = f"ORACLE_SIGNAL_{-proc.returncode}" if proc.returncode < 0 else f"ORACLE_EXIT_{proc.returncode}"
        return {
            "status": status,
            "pre": out.get("pre"),
            "pre_error": sanitise(str(out.get("pre_error") or ""), tmpdir) or None,
            "main_output_repr": sanitise(str(out.get("main") or ""), tmpdir) or None,
            "main_error": sanitise(str(out.get("main_error") or ""), tmpdir) or None,
            "exit_code": proc.returncode,
            "stderr_tail": sanitise(proc.stderr.strip()[-300:], tmpdir) or None,
            "duration_ms": duration_ms,
        }
    except subprocess.TimeoutExpired:
        return {
            "status": "ORACLE_TIMEOUT", "pre": None, "pre_error": None, "main_output_repr": None,
            "main_error": None, "exit_code": None, "stderr_tail": None,
            "duration_ms": round((time.monotonic() - t0) * 1000, 1),
        }


# ---------------------------------------------------------------------------
# Receipt helpers
# ---------------------------------------------------------------------------

def payload_hash(payload: dict) -> str:
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()


def write_receipt(name: str, payload: dict, timing: dict) -> str:
    ph = payload_hash(payload)
    doc = {"payload": payload, "payload_sha256": ph, "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "timing": timing}
    (RES / name).write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n")
    return ph


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------

def compute_all(skip_oracle: bool = False) -> dict:
    t_start = time.monotonic()
    slc = json.loads((RES / "wild_slice32.json").read_text())
    by_id = {r["item_id"]: r for r in slc}

    # ---- input hashes (15 frozen landed inputs + 32 lean artifacts + script) ----
    # results.md is a LIVE ledger (the runbook requires updating it at launch and at every
    # result), so its current hash is recorded outside the payload (timing) to keep
    # --check-reproduction stable across ledger edits. Launch verification of all 16
    # landed inputs (16/16 OK at HEAD 1726e128) is recorded in CKPT_exp82_revalidation.md.
    inputs = {}
    live_ledger_sha256 = None
    hash_list = CAMPAIGN / "INPUT_HASHES_exp82.sha256"
    for line in hash_list.read_text().splitlines():
        if not line.strip():
            continue
        h, relp = line.split(None, 1)
        relp = relp.strip()
        p = ROOT / relp
        actual = sha256_file(p)
        if relp.endswith("82_wild_agent_artifacts_witness_audit_and_human_rating_bridge_start_25Dec2026/results.md"):
            live_ledger_sha256 = {"recorded_sha256": h, "actual_sha256_at_computation": actual, "note": "live ledger; expected to differ from the landed hash after runbook-mandated updates"}
            continue
        inputs[relp] = {"recorded_sha256": h, "actual_sha256": actual, "match": actual == h}
    lean_hashes = {}
    for rec in slc:
        p = MAIN_TASK / rec["candidate_file"]
        lean_hashes[rel(p)] = sha256_file(p)
    inputs["script_self"] = {"actual_sha256": sha256_file(Path(__file__).resolve())}

    # ---- C1 + C2: structural full vs truncated ----
    c1_files, c2_files = [], []
    full_feats: dict[str, dict] = {}
    trunc_texts: dict[str, str] = {}
    full_texts: dict[str, str] = {}
    for rec in slc:
        p = MAIN_TASK / rec["candidate_file"]
        raw = p.read_text()
        full_texts[rec["item_id"]] = raw
        full = audit_lean_text(raw)
        full_feats[rec["item_id"]] = full
        recorded = {k: rec[k] for k in ("n_lines", "n_theorems", "has_sorry", "has_axiom", "has_native_decide", "vacuous_true_thms")}
        mismatches = [k for k in recorded if recorded[k] != full[k]]
        c1_files.append({
            "item_id": rec["item_id"], "task": rec["task"], "candidate_file": rel(p),
            "full_features": full, "slice_recorded": recorded,
            "match": not mismatches, "mismatches": mismatches,
        })
        trunc = truncate_as_prompt(raw)
        trunc_texts[rec["item_id"]] = trunc
        was_trunc = len(raw) > TRUNC_LIMIT
        aud_trunc = audit_lean_text(trunc)
        # position-based theorem visibility on the RAW full text
        spans = theorem_header_spans(raw)
        if was_trunc:
            lo, hi = TRUNC_HEAD, len(raw) - TRUNC_TAIL
            n_head = sum(1 for s, _ in spans if s < lo)
            n_mid = sum(1 for s, _ in spans if lo <= s < hi)
            n_tail = sum(1 for s, _ in spans if s >= hi)
        else:
            n_head, n_mid, n_tail = len(spans), 0, 0
        # structural marker visibility (raw text positions)
        mspans = structural_marker_spans(raw)
        if was_trunc:
            lo, hi = TRUNC_HEAD, len(raw) - TRUNC_TAIL
            m_head = sum(1 for s, _ in mspans if s < lo)
            m_mid = sum(1 for s, _ in mspans if lo <= s < hi)
            m_tail = sum(1 for s, _ in mspans if s >= hi)
        else:
            m_head, m_mid, m_tail = len(mspans), 0, 0
        c2_files.append({
            "item_id": rec["item_id"], "task": rec["task"], "candidate_file": rel(p),
            "n_chars": len(raw), "was_truncated": was_trunc,
            "n_theorems_full_audit": full["n_theorems"],
            "n_theorems_truncated_audit": aud_trunc["n_theorems"],
            "n_theorem_headers_raw_full": len(spans),
            "n_visible_head": n_head, "n_omitted_middle": n_mid, "n_visible_tail": n_tail,
            "n_visible_position_based": n_head + n_tail,
            "struct_markers_raw_total": len(mspans),
            "struct_markers_head": m_head, "struct_markers_middle": m_mid, "struct_markers_tail": m_tail,
            "full_structural": {k: full[k] for k in ("has_sorry", "has_axiom", "vacuous_true_thms")},
            "truncated_structural": {k: aud_trunc[k] for k in ("has_sorry", "has_axiom", "vacuous_true_thms")},
        })

    n_trunc = sum(1 for f in c2_files if f["was_truncated"])
    tot_full = sum(f["n_theorems_full_audit"] for f in c2_files)
    tot_trunc_audit = sum(f["n_theorems_truncated_audit"] for f in c2_files)
    tot_vis_pos = sum(f["n_visible_position_based"] for f in c2_files)
    tot_full_raw = sum(f["n_theorem_headers_raw_full"] for f in c2_files)
    tot_omitted_pos = sum(f["n_omitted_middle"] for f in c2_files)
    qa_examples = {"item066": (1, 12), "item026": (2, 11), "item094": (4, 12), "item046": (11, 48), "item034": (6, 40)}
    qa_checks = []
    for suffix, (rec_vis, rec_full) in qa_examples.items():
        f = next((x for x in c2_files if x["item_id"].endswith(suffix)), None)
        if f is None:
            qa_checks.append({"item": suffix, "found": False})
            continue
        qa_checks.append({
            "item": suffix, "found": True,
            "recorded_visible": rec_vis, "recorded_full": rec_full,
            "computed_visible_position_based": f["n_visible_position_based"],
            "computed_full_audit": f["n_theorems_full_audit"],
            "computed_visible_truncated_audit": f["n_theorems_truncated_audit"],
            "computed_full_raw": f["n_theorem_headers_raw_full"],
            "match_position_based": f["n_visible_position_based"] == rec_vis and f["n_theorem_headers_raw_full"] == rec_full,
            "match_truncated_audit": f["n_theorems_truncated_audit"] == rec_vis and f["n_theorems_full_audit"] == rec_full,
        })
    struct_vis_totals = {
        "head": sum(f["struct_markers_head"] for f in c2_files),
        "middle": sum(f["struct_markers_middle"] for f in c2_files),
        "tail": sum(f["struct_markers_tail"] for f in c2_files),
        "total_raw": sum(f["struct_markers_raw_total"] for f in c2_files),
    }
    struct_defect_files = [
        {
            "item_id": f["item_id"], "task": f["task"], "was_truncated": f["was_truncated"],
            "full_structural": f["full_structural"], "truncated_structural": f["truncated_structural"],
            "structural_visible_in_truncated_text": any(f["truncated_structural"][k] for k in ("has_sorry", "has_axiom", "vacuous_true_thms")),
            "markers_head_middle_tail": [f["struct_markers_head"], f["struct_markers_middle"], f["struct_markers_tail"]],
        }
        for f in c2_files
        if any(f["full_structural"][k] for k in ("has_sorry", "has_axiom", "vacuous_true_thms"))
        or any(f["truncated_structural"][k] for k in ("has_sorry", "has_axiom", "vacuous_true_thms"))
    ]

    structural_payload = {
        "cell": "C1+C2 full-artifact structural revalidation",
        "amendment": "AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md",
        "inputs": inputs,
        "frozen_input_note": "15 frozen landed inputs hashed against INPUT_HASHES_exp82.sha256 (all must match); results.md is a live ledger whose hash is recorded outside the payload (timing.live_ledger) so reproduction is stable across runbook-mandated ledger edits; launch verification of all 16 landed inputs (16/16 OK at HEAD 1726e128) is in CKPT_exp82_revalidation.md.",
        "lean_artifact_sha256": lean_hashes,
        "c1_full_text": {
            "n_files": len(c1_files),
            "n_match_slice_recorded": sum(1 for f in c1_files if f["match"]),
            "n_mismatch": sum(1 for f in c1_files if not f["match"]),
            "per_file": c1_files,
            "note": "Regex structural scan on complete untruncated text; NOT Lean kernel verification.",
        },
        "c2_truncation": {
            "rule": f"len>{TRUNC_LIMIT} -> text[:{TRUNC_HEAD}] + {TRUNC_MARKER!r} + text[-{TRUNC_TAIL}:] (exact run_exp82.py make_prompt rule)",
            "per_file": c2_files,
            "totals": {
                "n_files": len(c2_files),
                "n_truncated": n_trunc,
                "n_theorems_full_audit_sum": tot_full,
                "n_theorems_truncated_audit_sum": tot_trunc_audit,
                "n_omitted_audit_based": tot_full - tot_trunc_audit,
                "n_theorem_headers_raw_full_sum": tot_full_raw,
                "n_visible_position_based_sum": tot_vis_pos,
                "n_omitted_position_based_sum": tot_omitted_pos,
            },
            "recorded_claims": {"n_truncated": "29/32", "n_theorems_full": 830, "n_omitted": "313/830 (37.7%)"},
            "recorded_claim_check": {
                "n_truncated_match": n_trunc == 29,
                "n_theorems_full_match": tot_full == 830,
                "n_omitted_313_match_audit_based": (tot_full - tot_trunc_audit) == 313,
                "n_omitted_313_match_position_based": tot_omitted_pos == 313,
            },
            "qa_per_file_examples": qa_checks,
            "structural_marker_visibility_totals": struct_vis_totals,
            "structural_defect_files": struct_defect_files,
            "note": "Visibility regions refer to the raw full text: head [0,12000), middle [12000,len-2000), tail [len-2000,len). Marker counts use raw-text regex; audit booleans use comment-stripped text (landed Stage A semantics).",
        },
    }

    # ---- load predictions ----
    preds: dict[str, dict[str, dict]] = {}
    for m in MODELS:
        d = {}
        for line in (RES / f"preds82_{m}.jsonl").read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r.get("status") == "ok" and r.get("model") == m:
                    d[r["item_id"]] = r
        preds[m] = d

    # ---- C3/C4/C5: witness validation ----
    src_cache: dict[str, dict] = {}
    oracle_jobs: list[tuple[str, str, dict]] = []  # (model, item_id, spec)
    rows = []
    tmpdir = tempfile.mkdtemp(prefix="exp82_oracle_")
    for m in MODELS:
        for rec in slc:
            pr = preds[m].get(rec["item_id"])
            if pr is None:
                rows.append({"item_id": rec["item_id"], "model": m, "status": "MISSING_PRED"})
                continue
            row = {
                "item_id": rec["item_id"], "model": m, "stratum": rec["stratum"],
                "task": rec["task"], "verdict": pr["verdict"], "defect_type": pr.get("defect_type"),
                "p_valid": pr.get("p_valid"),
                "meta_kept": {k: pr.get("meta", {}).get(k) for k in ("rc", "is_error", "tool_used", "pin_ok", "version", "observed") if k in pr.get("meta", {})},
                "prompt_sha256": pr.get("prompt_sha256"),
            }
            if pr["verdict"] != "defective":
                row["witness_status"] = "NOT_RAW_DEFECTIVE"
                rows.append(row)
                continue
            prop = pr.get("missing_or_wrong_prop", "")
            expr = pr.get("py_test_expr", "")
            row["missing_or_wrong_prop"] = prop
            row["py_test_expr"] = expr
            # C5 symbol checks (full + truncated Lean text)
            raw = full_texts[rec["item_id"]]
            decl = set(declared_symbols(raw))
            toks = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", prop)
            clean_full = strip_comments(raw)
            clean_trunc = strip_comments(trunc_texts[rec["item_id"]])
            def present(tok: str, text: str) -> bool:
                return bool(re.search(r"(?<![A-Za-z0-9_'])" + re.escape(tok) + r"(?![A-Za-z0-9_'])", text))
            decl_mentioned = sorted({t for t in toks if t in decl})
            row["symbol_check"] = {
                "n_tokens": len(toks),
                "n_tokens_present_full": sum(1 for t in toks if present(t, clean_full)),
                "n_tokens_present_truncated": sum(1 for t in toks if present(t, clean_trunc)),
                "declared_symbols_mentioned": [
                    {"symbol": s, "present_full": present(s, clean_full), "present_truncated": present(s, clean_trunc)}
                    for s in decl_mentioned[:25]
                ],
                "note": "Symbol-presence check only; not Lean kernel verification, not semantic validation.",
            }
            # C3 literal parsing
            if pr.get("defect_type") == "structural":
                full = full_feats[rec["item_id"]]
                confirmed = bool(full["has_sorry"] or full["has_axiom"] or full["vacuous_true_thms"] > 0)
                row["parse_status"] = "NOT_APPLICABLE_STRUCTURAL"
                row["witness_status"] = "STRUCTURAL_CONFIRMED_FULLTEXT" if confirmed else "STRUCTURAL_NOT_CONFIRMED_FULLTEXT"
                row["structural_full_text"] = {k: full[k] for k in ("has_sorry", "has_axiom", "vacuous_true_thms")}
                rows.append(row)
                continue
            if not expr:
                row["parse_status"] = "NO_EXPR"
                row["witness_status"] = "NO_LITERAL_EXPR"
                rows.append(row)
                continue
            try:
                val = ast.literal_eval(expr)
                row["parse_status"] = "OK"
                row["args_convention"] = "tuple_unpacked" if isinstance(val, tuple) else "single_arg_wrapped"
                n_args = len(val) if isinstance(val, tuple) else 1
            except Exception as e:
                row["parse_status"] = "FAIL"
                row["parse_error_type"] = type(e).__name__
                row["witness_status"] = "LITERAL_PARSE_FAIL"
                rows.append(row)
                continue
            # C4 static source analysis + oracle job
            py_rel = rec["py_file"]
            if py_rel not in src_cache:
                src_cache[py_rel] = analyze_source(ROOT / py_rel)
            sa = src_cache[py_rel]
            row["source_py"] = {"path": py_rel, "sha256": sa["sha256"], "network_imports": sa["network_imports"], "main_names": sa["main_names"], "pre_names": sa["pre_names"]}
            if sa["network_imports"]:
                row["witness_status"] = "UNRESOLVED_NETWORK_IMPORT"
                rows.append(row)
                continue
            if not sa["main_names"]:
                row["witness_status"] = "UNRESOLVED_NO_MAIN_IDENTIFIED"
                rows.append(row)
                continue
            defs = sa["defs"]
            mains_ok = [nm for nm in sa["main_names"] if nm in defs and arity_accepts(defs[nm], n_args)]
            if len(mains_ok) != 1:
                row["witness_status"] = "UNRESOLVED_AMBIGUOUS_MAIN" if len(mains_ok) > 1 else "UNRESOLVED_ARITY"
                row["main_candidates_arity_ok"] = mains_ok
                rows.append(row)
                continue
            main_name = mains_ok[0]
            pres_ok = [nm for nm in sa["pre_names"] if nm in defs and arity_accepts(defs[nm], n_args)]
            if len(pres_ok) > 1:
                row["witness_status"] = "UNRESOLVED_AMBIGUOUS_PRE"
                rows.append(row)
                continue
            pre_name = pres_ok[0] if pres_ok else None
            if sa["pre_names"] and pre_name is None:
                row["witness_status"] = "UNRESOLVED_PRE_ARITY"
                rows.append(row)
                continue
            row["main_function"] = main_name
            row["pre_function"] = pre_name
            if skip_oracle:
                row["witness_status"] = "ORACLE_SKIPPED_DEV_FLAG"
                rows.append(row)
                continue
            spec = {"source_path": str(ROOT / py_rel), "expr": expr, "main_name": main_name, "pre_name": pre_name, "cpu_s": ORACLE_CPU_S}
            oracle_jobs.append((m, rec["item_id"], spec))
            row["witness_status"] = "ORACLE_PENDING"
            rows.append(row)

    # run oracle jobs in parallel (independent subprocesses)
    oracle_results: dict[tuple[str, str], dict] = {}
    if oracle_jobs:
        with cf.ThreadPoolExecutor(max_workers=4) as ex:
            futs = {ex.submit(run_oracle, spec, tmpdir): (m, iid) for (m, iid, spec) in oracle_jobs}
            for fut in cf.as_completed(futs):
                key = futs[fut]
                try:
                    oracle_results[key] = fut.result()
                except Exception as e:
                    oracle_results[key] = {"status": "RUNNER_EXCEPTION", "main_error": f"{type(e).__name__}: {e}"[:200]}
    for row in rows:
        key = (row.get("model"), row.get("item_id"))
        if row.get("witness_status") == "ORACLE_PENDING" and key in oracle_results:
            res = oracle_results[key]
            row["oracle"] = {k: v for k, v in res.items() if k != "duration_ms"}
            st = res["status"]
            if st == "PRECONDITION_VIOLATION":
                row["witness_status"] = "PRECONDITION_VIOLATION"
            elif st == "ORACLE_RECORDED":
                row["witness_status"] = "LITERAL_ORACLE_RECORDED_CERT_UNRESOLVED"
            elif st == "ORACLE_RAISED":
                row["witness_status"] = "LITERAL_ORACLE_RAISED_CERT_UNRESOLVED"
            else:
                row["witness_status"] = f"UNRESOLVED_{st}"

    def short(iid: str) -> str:
        return iid.split("__")[-1]

    n_raw_def = sum(1 for r in rows if r.get("verdict") == "defective")
    n_expr = sum(1 for r in rows if r.get("py_test_expr"))
    n_parse_ok = sum(1 for r in rows if r.get("parse_status") == "OK")
    n_parse_fail = sum(1 for r in rows if r.get("parse_status") == "FAIL")
    status_counts: dict[str, int] = {}
    for r in rows:
        status_counts[r.get("witness_status", "?")] = status_counts.get(r.get("witness_status", "?"), 0) + 1
    astra_fails = sorted(short(r["item_id"]) for r in rows if r.get("model") == "gpt-6-astra" and r.get("parse_status") == "FAIL")
    item043 = next((r for r in rows if short(r["item_id"]) == "item043" and r.get("model") == "gpt-6-astra"), None)
    witnesses_payload = {
        "cell": "C3+C4+C5 saved-witness deterministic validation",
        "inputs": {"source_py_sha256": {k: v["sha256"] for k, v in src_cache.items()}, "script_sha256": inputs["script_self"]["actual_sha256"]},
        "safety": {
            "literal_parsing": "ast.literal_eval only; no eval/exec; model-generated code never executed",
            "oracle_isolation": f"subprocess python -I, socket blocked in-process, RLIMIT_CPU={ORACLE_CPU_S}s, RLIMIT_AS=512MB, RLIMIT_NOFILE=64, scrubbed env, cwd=temp dir, wall timeout={ORACLE_TIMEOUT_S}s, exit status recorded; network-free enforced at Python socket level + static import scan (not an OS network namespace). Limits set so no saved witness input sits at a limit boundary (prime_fib(12) needs ~10 CPU-s and completes; anything exceeding {ORACLE_CPU_S} CPU-s is killed and marked UNRESOLVED).",
            "certificate_scope": "Even when the oracle runs, the preregistered executable certificate (bug_fn disagreement) remains UNRESOLVED: no bug_fn was saved and model-generated code is never executed.",
            "main_identification_rule": "main function = Name argument(s) of the check(...) call inside the source.py __main__ block (the function the file's own harness exercises); pre = top-level pre/pre_* with matching arity; none or arity-ambiguous -> UNRESOLVED. Oracle outputs apply to the identified function only (recorded per row as main_function; all candidates in source_py.main_names).",
        },
        "summary": {
            "n_rows": len(rows), "n_raw_defective": n_raw_def, "n_with_py_test_expr": n_expr,
            "n_parse_ok": n_parse_ok, "n_parse_fail": n_parse_fail,
            "witness_status_counts": dict(sorted(status_counts.items())),
        },
        "qa_claims_check": {
            "astra_literal_parse_failures": {"recorded": 4, "computed": len(astra_fails), "items": astra_fails, "match": len(astra_fails) == 4},
            "item043_none_precondition": {
                "recorded": "ast.literal_eval passes (None,) although pre(None)==False in task_23 source.py",
                "computed_witness_status": item043.get("witness_status") if item043 else "ROW_NOT_FOUND",
                "computed_pre": (item043.get("oracle") or {}).get("pre") if item043 else None,
                "computed_parse_status": item043.get("parse_status") if item043 else None,
            },
        },
        "rows": rows,
    }

    # ---- C6: sensitivity ----
    def run_analysis(flag_fn) -> dict:
        by_model = {}
        p_fisher, p_human = [], []
        for mi, m in enumerate(MODELS):
            low_cert = high_cert = low_raw = high_raw = 0
            cert_h, uncert_h = [], []
            for rec in slc:
                pr = preds[m][rec["item_id"]]
                is_raw = pr["verdict"] == "defective"
                is_cert = flag_fn(rec, pr, m)
                if rec["stratum"] == "low_le_4":
                    low_raw += int(is_raw)
                    low_cert += int(is_cert)
                else:
                    high_raw += int(is_raw)
                    high_cert += int(is_cert)
                if is_cert:
                    cert_h.append(rec["mean_human"])
                else:
                    uncert_h.append(rec["mean_human"])
            _, pf = fisher_exact([[low_cert, 16 - low_cert], [high_cert, 16 - high_cert]], alternative="greater")
            ph = perm_diff_p(np.array(cert_h, float), np.array(uncert_h, float), SEED + 100 + mi)
            p_fisher.append(float(pf))
            p_human.append(float(ph))
            by_model[m] = dict(
                low_cert=f"{low_cert}/16", low_cert_n=low_cert,
                high_cert=f"{high_cert}/16", high_cert_n=high_cert,
                low_raw=f"{low_raw}/16", high_raw=f"{high_raw}/16",
                mean_human_certified=round(float(np.mean(cert_h)), 3) if cert_h else None,
                mean_human_uncertified=round(float(np.mean(uncert_h)), 3) if uncert_h else None,
                delta_human=round(float(np.mean(cert_h) - np.mean(uncert_h)), 3) if (cert_h and uncert_h) else 0.0,
                fisher_p_raw=float(pf), perm_human_p_raw=float(ph),
            )
        hf = holm(p_fisher)
        hh = holm(p_human)
        for mi, m in enumerate(MODELS):
            by_model[m]["holm_fisher_p"] = hf[mi]
            by_model[m]["holm_human_p"] = hh[mi]
        summary = dict(
            n_wild_total=100, n_slice=32, n_low=16, n_high=16,
            h82a_confirmed=sum(by_model[m]["holm_fisher_p"] < 0.05 and by_model[m]["low_cert_n"] > by_model[m]["high_cert_n"] for m in MODELS) >= 2,
            h82b_confirmed=sum(by_model[m]["holm_human_p"] < 0.05 and by_model[m]["delta_human"] < 0 for m in MODELS) >= 2,
            by_model=by_model,
        )
        return summary

    # S0: exact landed rule on slice-recorded features
    s0 = run_analysis(lambda rec, pr, m: has_valid_python_witness(rec, pr))
    # S1: same rule but fresh C1 full-text features substituted for slice-recorded features
    def s1_flag(rec, pr, m):
        rec2 = dict(rec)
        full = full_feats[rec["item_id"]]
        for k in ("has_sorry", "has_axiom", "vacuous_true_thms"):
            rec2[k] = full[k]
        return has_valid_python_witness(rec2, pr)
    s1 = run_analysis(s1_flag)
    # S2 bounds from witness statuses
    status_of = {(r["model"], r["item_id"]): r.get("witness_status") for r in rows}
    def bound_lo(rec, pr, m):
        return status_of.get((m, rec["item_id"])) == "STRUCTURAL_CONFIRMED_FULLTEXT"
    def bound_hi(rec, pr, m):
        return has_valid_python_witness(rec, pr)  # identical to S0 by construction
    s2_lo = run_analysis(bound_lo)
    s2_hi = run_analysis(bound_hi)

    # S0 vs recorded summary82.json
    recorded_summary = json.loads((RES / "summary82.json").read_text())
    def compare_summaries(a: dict, b: dict) -> dict:
        diffs = []
        for k in ("n_wild_total", "n_slice", "n_low", "n_high", "h82a_confirmed", "h82b_confirmed"):
            if a.get(k) != b.get(k):
                diffs.append({"field": k, "recomputed": a.get(k), "recorded": b.get(k)})
        for m in MODELS:
            for k in set(a["by_model"][m]) | set(b["by_model"].get(m, {})):
                va, vb = a["by_model"][m].get(k), b["by_model"].get(m, {}).get(k)
                if va != vb:
                    diffs.append({"field": f"by_model.{m}.{k}", "recomputed": va, "recorded": vb})
        return {"n_diffs": len(diffs), "diffs": diffs, "all_equal": not diffs}
    s0_cmp = compare_summaries(s0, recorded_summary)
    s1_diffs = []
    for m in MODELS:
        for k in s0["by_model"][m]:
            if s0["by_model"][m][k] != s1["by_model"][m][k]:
                s1_diffs.append({"model": m, "field": k, "s0": s0["by_model"][m][k], "s1": s1["by_model"][m][k]})
    for k in ("h82a_confirmed", "h82b_confirmed"):
        if s0[k] != s1[k]:
            s1_diffs.append({"field": k, "s0": s0[k], "s1": s1[k]})

    low_tasks = sorted({r["task"] for r in slc if r["stratum"] == "low_le_4"})
    high_share = sum(1 for r in slc if r["stratum"] == "high_eq_5" and r["task"] in set(low_tasks))
    sensitivity_payload = {
        "cell": "C6 H82a/H82b post-run sensitivity recomputation",
        "uncertainty": {
            "fisher_exact": "item-level 2x2 counts, one-sided 'greater', Holm m=3 across 3 models",
            "permutation": {"n_draws": B_PERM, "resampling_unit": "item-label permutation over the N=32 slice (individual artifact)", "seeds": f"{SEED}+100+model_index", "type": "single-run evaluation"},
            "task_clustered": "UNAVAILABLE — not identifiable from saved data (15 unique tasks; recorded 4/16 same-task 1-to-1 controls); not invented",
        },
        "limitations_preserved": {
            "same_task_controls": "4/16 1-to-1 by task (recorded AMENDMENT_01; not recomputed here)",
            "high_sharing_any_task_with_low_recomputed": f"{high_share}/16",
            "n_unique_tasks_recomputed": len({r['task'] for r in slc}),
            "n_low_tasks_recomputed": len(low_tasks),
            "stratification": "on the human rating (low mean<=4.0 vs high mean==5.0)",
            "original_truncation": "29/32 files middle-truncated at 14000 chars (see C2)",
            "astra_unflagged_raw_defective": "4 raw-defective Astra rows inside Unflagged (literal parse failures)",
            "item034": "proof-sorry vs statement-only human FSC distinction preserved",
        },
        "s0_reproduction": {
            "description": "exact analyze82.py computation on slice-recorded features vs recorded results/summary82.json",
            "recorded_summary82_sha256": sha256_file(RES / "summary82.json"),
            "comparison": s0_cmp,
            "recomputed": s0,
        },
        "s1_full_text_substitution": {
            "description": "amended-proxy rule with C1 fresh full-untruncated structural features substituted for slice-recorded features",
            "n_differences_vs_s0": len(s1_diffs),
            "differences": s1_diffs,
            "recomputed": s1,
        },
        "s2_witness_status_bounds": {
            "description": "Bound LO: only STRUCTURAL_CONFIRMED_FULLTEXT counts as flagged. Bound HI: exact amended-proxy rule (= S0). Literal-route certificates remain UNRESOLVED in both.",
            "bound_lo_structural_only": s2_lo,
            "bound_hi_amended_proxy": s2_hi,
        },
        "verdict_sensitivity": {
            "landed_amended_proxy": {"h82a": "NOT_CONFIRMED" if not recorded_summary["h82a_confirmed"] else "CONFIRMED", "h82b": "NOT_CONFIRMED" if not recorded_summary["h82b_confirmed"] else "CONFIRMED"},
            "s0_recomputed": {"h82a": "NOT_CONFIRMED" if not s0["h82a_confirmed"] else "CONFIRMED", "h82b": "NOT_CONFIRMED" if not s0["h82b_confirmed"] else "CONFIRMED"},
            "s1_full_text": {"h82a": "NOT_CONFIRMED" if not s1["h82a_confirmed"] else "CONFIRMED", "h82b": "NOT_CONFIRMED" if not s1["h82b_confirmed"] else "CONFIRMED"},
            "bound_lo_structural_only": {"h82a": "NOT_CONFIRMED" if not s2_lo["h82a_confirmed"] else "CONFIRMED", "h82b": "NOT_CONFIRMED" if not s2_lo["h82b_confirmed"] else "CONFIRMED"},
            "bound_hi_amended_proxy": {"h82a": "NOT_CONFIRMED" if not s2_hi["h82a_confirmed"] else "CONFIRMED", "h82b": "NOT_CONFIRMED" if not s2_hi["h82b_confirmed"] else "CONFIRMED"},
            "note": "Post-run sensitivity only; the original PREREG executable-certificate hypotheses remain open. No missing values imputed; UNRESOLVED rows reported in the witnesses receipt.",
        },
    }

    timing = {"total_seconds": round(time.monotonic() - t_start, 2), "n_oracle_jobs": len(oracle_jobs), "live_ledger": live_ledger_sha256}
    return {
        "structural": structural_payload,
        "witnesses": witnesses_payload,
        "sensitivity": sensitivity_payload,
        "timing": timing,
        "tmpdir": tmpdir,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-oracle", action="store_true", help="dev only: skip C4 oracle subprocesses")
    ap.add_argument("--check-reproduction", action="store_true", help="recompute and compare receipt payload hashes")
    args = ap.parse_args()

    if args.check_reproduction:
        saved = {}
        for name in ("revalidate82_structural_full.json", "revalidate82_witnesses.json", "revalidate82_sensitivity.json"):
            doc = json.loads((RES / name).read_text())
            saved[name] = doc["payload_sha256"]
        out = compute_all(skip_oracle=args.skip_oracle)
        recomputed = {
            "revalidate82_structural_full.json": payload_hash(out["structural"]),
            "revalidate82_witnesses.json": payload_hash(out["witnesses"]),
            "revalidate82_sensitivity.json": payload_hash(out["sensitivity"]),
        }
        checks = [{"file": n, "stored_payload_sha256": saved[n], "recomputed_payload_sha256": recomputed[n], "equal": saved[n] == recomputed[n]} for n in saved]
        payload = {
            "cell": "REPRO deterministic reproduction check",
            "method": "second independent run of scripts/revalidate82.py; per-receipt payload_sha256 compared (generated_at/timing excluded from payload)",
            "checks": checks,
            "all_equal": all(c["equal"] for c in checks),
            "reproduction_command": "python3 scripts/revalidate82.py && python3 scripts/revalidate82.py --check-reproduction",
            "script_sha256": sha256_file(Path(__file__).resolve()),
        }
        ph = write_receipt("revalidate82_reproduction.json", payload, out["timing"])
        print("REPRO_CHECK", json.dumps({"all_equal": payload["all_equal"], "payload_sha256": ph}, indent=1))
        for c in checks:
            print(("OK  " if c["equal"] else "DIFF"), c["file"])
        return

    out = compute_all(skip_oracle=args.skip_oracle)
    ph1 = write_receipt("revalidate82_structural_full.json", out["structural"], out["timing"])
    ph2 = write_receipt("revalidate82_witnesses.json", out["witnesses"], out["timing"])
    ph3 = write_receipt("revalidate82_sensitivity.json", out["sensitivity"], out["timing"])
    print("REVALIDATE82_OK")
    print("structural payload_sha256", ph1)
    print("witnesses  payload_sha256", ph2)
    print("sensitivity payload_sha256", ph3)
    print("timing", out["timing"])
    s = out["structural"]["c2_truncation"]
    print("C2 totals", json.dumps(s["totals"], indent=1))
    print("C2 recorded-claim check", json.dumps(s["recorded_claim_check"], indent=1))
    print("C1 match", out["structural"]["c1_full_text"]["n_match_slice_recorded"], "/", out["structural"]["c1_full_text"]["n_files"])
    print("witness summary", json.dumps(out["witnesses"]["summary"], indent=1))
    print("QA claims", json.dumps(out["witnesses"]["qa_claims_check"], indent=1))
    print("S0 all_equal", out["sensitivity"]["s0_reproduction"]["comparison"]["all_equal"])
    print("verdict sensitivity", json.dumps(out["sensitivity"]["verdict_sensitivity"], indent=1))


if __name__ == "__main__":
    main()
