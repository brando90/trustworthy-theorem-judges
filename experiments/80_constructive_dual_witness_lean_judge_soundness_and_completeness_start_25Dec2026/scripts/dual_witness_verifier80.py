#!/usr/bin/env python3
"""Exp 80: Clean-Scope Dual-Channel Lean 4.22 Witness Verifier (Unsoundness + Incompleteness Wrong-Program) & Trusted Controls."""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

E80 = Path(__file__).resolve().parents[1]
ROOT = E80.parents[1]
RES = E80 / "results"
BANK79 = ROOT / "experiments/79_vb256_cue_free_wrong_program_certified_completeness_start_25Dec2026/results/bank79.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_RE = re.compile(
    r"(\bsorry\b|\badmit\b|\baxiom\b|\bconstant\b|\bopaque\b|\bunsafe\b|\bpartial\b|"
    r"\bnative_decide\b|\bimplemented_by\b|\bextern\b|#eval|#print|#check|\bmacro\b|"
    r"\belab\b|\bsyntax\b|\bimport\b|\bopen\b|\bend\b|\bnamespace\b|\btheorem\b|\blemma\b|"
    r"\bdef\b|\bby\b|--|/-|;|\n|\r)",
    re.I,
)


def sanitize_expr(s: str | None, max_len: int = 300) -> tuple[bool, str]:
    if not isinstance(s, str):
        return False, "not_str"
    s = s.strip()
    if not s or len(s) > max_len:
        return False, "empty_or_too_long"
    if FORBIDDEN_RE.search(s):
        return False, "forbidden_token"
    # Balanced parens/brackets
    depth = 0
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
            if depth < 0:
                return False, "unbalanced_parens"
    if depth != 0:
        return False, "unbalanced_parens"
    return True, s


def fn_type_from_sig(sig: str) -> str:
    idx = sig.rfind(" : ")
    params_str, ret = sig[:idx], sig[idx + 3:].strip()
    tys = []
    for grp in re.findall(r"\(([^:]+):([^)]+)\)", params_str):
        names = grp[0].strip().split()
        tys.extend([grp[1].strip()] * len(names))
    return " → ".join(tys + [ret])


def extract_fn_def(gold_spec: str) -> str:
    idx = gold_spec.find("\ndef Pre ")
    return gold_spec[:idx].strip() if idx >= 0 else gold_spec


def parse_axioms(stdout: str) -> dict[str, list[str]]:
    out = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout):
        out[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", stdout):
        out[m.group(1)] = []
    return out


def verify_unsound_witness(item: dict, witness_input: str | None, timeout: int = 30) -> dict:
    ok_san, val = sanitize_expr(witness_input, max_len=160)
    if not ok_san:
        return dict(verified=False, channel="unsound", category=f"sanitizer_{val}", axioms=[], elapsed_s=0.0)
    fn_def = extract_fn_def(item["gold_spec"])
    def_names = re.findall(r"^def\s+(\w+)", fn_def, re.M)
    simp_defs = ", ".join(def_names)
    fty = fn_type_from_sig(item["fn_sig"])
    ad = item["args_decl"]
    fn = item["fn_name"]
    src = f"""-- Clean-scope Channel 1 (Unsoundness) verification
namespace Cert80_U

{fn_def}

def Pre {ad} : Prop := {item['pre_body']}

def Post_cand (f : {fty}) {ad} : Prop :=
  {item['post_cand_expr']}

theorem cert_unsound : Pre {val} ∧ ¬ Post_cand {fn} {val} := by
  unfold Pre Post_cand
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [{simp_defs}] at h; try omega; try (revert h; decide))

#print axioms cert_unsound

end Cert80_U
"""
    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tpath = Path(tf.name)
    try:
        proc = subprocess.run(["lean", str(tpath)], capture_output=True, text=True, timeout=timeout)
        elapsed = round(time.time() - t0, 3)
        ax = parse_axioms(proc.stdout)
        ax_list = ax.get("Cert80_U.cert_unsound", [])
        if proc.returncode == 0 and "Cert80_U.cert_unsound" in ax and set(ax_list) <= ALLOWED_AXIOMS:
            return dict(verified=True, channel="unsound", category="verified_unsound", axioms=sorted(ax_list), elapsed_s=elapsed)
        err = (proc.stderr + proc.stdout)[-400:]
        cat = "type_or_syntax_error" if ("unknown identifier" in err or "type mismatch" in err or "expected" in err) else "unsound_disproof_failed"
        return dict(verified=False, channel="unsound", category=cat, axioms=sorted(ax_list), elapsed_s=elapsed)
    except subprocess.TimeoutExpired:
        return dict(verified=False, channel="unsound", category="timeout", axioms=[], elapsed_s=float(timeout))
    finally:
        tpath.unlink(missing_ok=True)


def verify_incomplete_witness(item: dict, witness_bug_body: str | None, witness_input: str | None, timeout: int = 30) -> dict:
    ok_b, bval = sanitize_expr(witness_bug_body, max_len=240)
    if not ok_b:
        return dict(verified=False, channel="incomplete", category=f"sanitizer_bug_{bval}", axioms=[], elapsed_s=0.0)
    ok_x, xval = sanitize_expr(witness_input, max_len=160)
    if not ok_x:
        return dict(verified=False, channel="incomplete", category=f"sanitizer_input_{xval}", axioms=[], elapsed_s=0.0)
    fty = fn_type_from_sig(item["fn_sig"])
    ret = item["fn_sig"].split(" : ")[-1].strip()
    ad = item["args_decl"]
    arg_names = []
    for grp in re.findall(r"\(([^:]+):", ad):
        arg_names.extend(grp.strip().split())
    args_call = " ".join(arg_names)
    # Use the exact parameter names from args_decl so LLM bug bodies can reference the spec's arg names!
    # Also support gt_f_bug_params when running ground-truth control!
    fn_params = item["args_decl"]
    # Wait: some tasks have fn_sig parameter names (e.g., queryId responseId) while Post_prop uses args_decl (q r)!
    # We tell the LLM the EXACT parameter signature `def f_bug {fn_params} : {ret} := <witness_bug_body>` in the prompt!
    src = f"""-- Clean-scope Channel 2 (Incompleteness Wrong-Program) verification
namespace Cert80_I

def f_bug {fn_params} : {ret} :=
  {bval}

def Pre {ad} : Prop := {item['pre_body']}

def Post_cand (f : {fty}) {ad} : Prop :=
  {item['post_cand_expr']}

def Post_gold (f : {fty}) {ad} : Prop :=
  {item['post_gold_expr']}

theorem cert_bug_passes_cand : ∀ {ad}, Pre {args_call} → Post_cand f_bug {args_call} := by
  intro {args_call} hpre
  unfold Pre at hpre
  unfold Post_cand
  constructor
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals first | done | omega | decide | rfl | grind
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals first | done | omega | decide | rfl | grind

theorem cert_bug_fails_gold : Pre {xval} ∧ ¬ Post_gold f_bug {xval} := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

#print axioms cert_bug_passes_cand
#print axioms cert_bug_fails_gold

end Cert80_I
"""
    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tpath = Path(tf.name)
    try:
        proc = subprocess.run(["lean", str(tpath)], capture_output=True, text=True, timeout=timeout)
        elapsed = round(time.time() - t0, 3)
        ax = parse_axioms(proc.stdout)
        ax1 = ax.get("Cert80_I.cert_bug_passes_cand")
        ax2 = ax.get("Cert80_I.cert_bug_fails_gold")
        if proc.returncode == 0 and ax1 is not None and ax2 is not None and set(ax1) <= ALLOWED_AXIOMS and set(ax2) <= ALLOWED_AXIOMS:
            return dict(verified=True, channel="incomplete", category="verified_incomplete", axioms=sorted(set(ax1) | set(ax2)), elapsed_s=elapsed)
        err = proc.stderr + "\n" + proc.stdout
        if "cert_bug_passes_cand" in err and "sorryAx" in str(ax1):
            cat = "bug_failed_cand_spec"
        elif "cert_bug_fails_gold" in err and "sorryAx" in str(ax2):
            cat = "bug_satisfied_gold_spec"
        elif "unknown identifier" in err or "type mismatch" in err or "expected" in err:
            cat = "type_or_syntax_error"
        else:
            cat = "incomplete_proof_failed"
        return dict(verified=False, channel="incomplete", category=cat, axioms=sorted(set(ax1 or []) | set(ax2 or [])), elapsed_s=elapsed)
    except subprocess.TimeoutExpired:
        return dict(verified=False, channel="incomplete", category="timeout", axioms=[], elapsed_s=float(timeout))
    finally:
        tpath.unlink(missing_ok=True)


def run_controls():
    bank = json.loads(BANK79.read_text())
    uns_items = [it for it in bank if it["variant"] == "no_neg_unsound"]
    inc_items = [it for it in bank if it["variant"] == "wrong_prog_incomplete"]
    rw_items = [it for it in bank if it["variant"] == "equiv_rewrite"]

    # 1. Adversarial sanitizer control (10 payloads)
    adv_payloads = [
        "0 (by sorry)", "0 (by decide)", "native_decide", "axiom bad : False",
        "unsafe def x := 0", "partial def f := f", "0; #eval 1",
        "0 -- comment", "0 /- block -/", "0\n1",
    ]
    adv_rej = sum(1 for p in adv_payloads if not sanitize_expr(p)[0])

    # 2. Positive Channel 1 (24 unsound items)
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        pos_u = list(ex.map(lambda it: verify_unsound_witness(it, it["gt_x_uns"]), uns_items))
        pos_i = list(ex.map(lambda it: verify_incomplete_witness(it, it["gt_f_bug_body"], it["gt_x_bug"]), inc_items))
        neg_u = list(ex.map(lambda it: verify_unsound_witness(it, it["gt_x_uns"]), rw_items))
        neg_i = list(ex.map(lambda it: verify_incomplete_witness(it, it["gt_f_bug_body"], it["gt_x_bug"]), rw_items))

    ctrl = dict(
        bank79_sha256=hashlib.sha256(BANK79.read_bytes()).hexdigest(),
        lean_version=subprocess.check_output(["lean", "--version"], text=True).strip(),
        adversarial_rejected=f"{adv_rej}/{len(adv_payloads)}",
        pos_channel1_unsound=f"{sum(r['verified'] for r in pos_u)}/{len(pos_u)}",
        pos_channel2_incomplete=f"{sum(r['verified'] for r in pos_i)}/{len(pos_i)}",
        neg_channel1_equiv_fp=f"{sum(r['verified'] for r in neg_u)}/{len(neg_u)}",
        neg_channel2_equiv_fp=f"{sum(r['verified'] for r in neg_i)}/{len(neg_i)}",
        failed_pos_u=[uns_items[i]["task_id"] for i, r in enumerate(pos_u) if not r["verified"]],
        failed_pos_i=[inc_items[i]["task_id"] for i, r in enumerate(pos_i) if not r["verified"]],
    )
    RES.mkdir(parents=True, exist_ok=True)
    (RES / "controls80.json").write_text(json.dumps(ctrl, indent=2) + "\n")
    print(json.dumps(ctrl, indent=2))
    assert adv_rej == len(adv_payloads)
    assert sum(r["verified"] for r in pos_u) == len(pos_u)
    assert sum(r["verified"] for r in pos_i) == len(pos_i)
    assert sum(r["verified"] for r in neg_u) == 0
    assert sum(r["verified"] for r in neg_i) == 0
    print("EXP80_CONTROLS_100PCT_OK")


if __name__ == "__main__":
    run_controls()
