#!/usr/bin/env python3
"""Splice-proof Reference-Free Dual-Channel Executable-Oracle + Lean 4.22.0 Witness Verifier (Exp 81).

ZERO human gold Lean specification is used in either channel:
  - Channel 1 (Soundness): verifies `∃ args, Pre args ∧ ¬ Post_cand fn_def args` in clean Lean 4.22.0
    (standard axioms only) AND verifies `pre_condition(x)` + `source.py(x) == fn_def(x)` by executing source.py.
  - Channel 2 (Completeness): verifies `∃ f_bug, (∀ args, Pre args → Post_cand f_bug args) ∧
    (∃ args, Pre args ∧ f_bug args ≠ fn_def args)` in clean Lean 4.22.0 (standard axioms only)
    AND verifies `pre_condition(x_diff)` + `source.py(x_diff)` by executing source.py.
"""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import importlib.util
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

E81 = Path(__file__).resolve().parents[1]
ROOT = E81.parents[1]
RES = E81 / "results"
VB256 = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v2_vb256/inputs/vb256"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_TOKENS = [
    "sorry", "admit", "axiom", "native_decide", "ofReduceBool", "unsafe", "partial",
    "set_option", "import", "theorem", "lemma", "def ", "structure ", "inductive ",
    ":=", "by ", ";", "\n", "\r", "--", "/-", "#eval", "#print", "IO.", "System.",
]

_PY_MOD_CACHE: dict[str, object] = {}


def sig_to_type(fn_sig: str) -> str:
    m = re.match(r"^(.*)\s*:\s*([^:]+)$", fn_sig.strip())
    assert m, f"Bad fn_sig: {fn_sig}"
    params_part, ret_type = m.group(1).strip(), m.group(2).strip()
    types = []
    for grp in re.findall(r"\(([^)]+)\)", params_part):
        names_str, ty = grp.split(":")
        types.extend([ty.strip()] * len(names_str.strip().split()))
    return " → ".join(types + [ret_type])


def arg_vars_and_types(args_decl: str) -> tuple[list[str], list[str]]:
    vars_list, types_list = [], []
    for grp in re.findall(r"\(([^)]+)\)", args_decl):
        names_str, ty = grp.split(":")
        for nm in names_str.strip().split():
            vars_list.append(nm)
            types_list.append(ty.strip())
    return vars_list, types_list


def sanitize_expr(s: str, max_len: int = 300) -> tuple[bool, str]:
    if not isinstance(s, str):
        return False, "not_string"
    s = s.strip()
    if not s or len(s) > max_len:
        return False, "empty_or_too_long"
    low = s.lower()
    for tok in BANNED_TOKENS:
        if tok.lower() in low:
            return False, f"banned_token:{tok.strip()}"
    depth = 0
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return False, "unbalanced_parens"
    if depth != 0:
        return False, "unbalanced_parens"
    return True, s


def parse_args_tokens(x_args, expected_types: list[str]) -> tuple[bool, list[str], list]:
    """Parse concrete Nat/Bool witness arguments (list, int/bool scalar, space- or comma-separated) into Lean + Python values."""
    if isinstance(x_args, list):
        toks = [str(v).strip() for v in x_args]
    elif isinstance(x_args, bool):
        toks = ["true" if x_args else "false"]
    elif isinstance(x_args, int):
        toks = [str(x_args)]
    elif isinstance(x_args, str):
        s = x_args.strip()
        if s.startswith("[") and s.endswith("]"):
            s = s[1:-1]
        toks = [t for t in re.split(r"[\s,]+", s.strip()) if t]
    else:
        return False, [], []
    if len(toks) != len(expected_types):
        return False, [], []
    lean_lits, py_vals = [], []
    for tok, ty in zip(toks, expected_types):
        if ty == "Bool":
            if tok.lower() == "true":
                lean_lits.append("true"); py_vals.append(True)
            elif tok.lower() == "false":
                lean_lits.append("false"); py_vals.append(False)
            else:
                return False, [], []
        elif ty == "Nat":
            if not re.fullmatch(r"\d+", tok):
                return False, [], []
            v = int(tok)
            if v > 10_000_000:
                return False, [], []
            lean_lits.append(str(v)); py_vals.append(v)
        else:
            return False, [], []
    return True, lean_lits, py_vals


def check_python_oracle(item: dict, py_vals: list) -> tuple[bool, str, object]:
    tid = item["task_id"]
    if tid not in _PY_MOD_CACHE:
        sp = VB256 / tid / "source.py"
        spec = importlib.util.spec_from_file_location(f"py_ora_{tid}", sp)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _PY_MOD_CACHE[tid] = mod
    mod = _PY_MOD_CACHE[tid]
    if hasattr(mod, "pre_condition"):
        try:
            if not mod.pre_condition(*py_vals):
                return False, "py_pre_false", None
        except Exception as e:
            return False, f"py_pre_err:{e}", None
    py_fn = getattr(mod, item["py_fn"])
    try:
        out = py_fn(*py_vals)
        return True, "py_ok", out
    except Exception as e:
        return False, f"py_exec_err:{e}", None


def _run_lean(src: str, thm_name: str, timeout: int = 25) -> tuple[bool, str, list[str], float]:
    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        path = Path(tf.name)
    try:
        p = subprocess.run(["lean", str(path)], capture_output=True, text=True, timeout=timeout)
        dt = time.time() - t0
        if p.returncode != 0:
            return False, "lean_failed", [], dt
        axioms = None
        for line in p.stdout.splitlines():
            m = re.match(rf"'{thm_name}' depends on axioms: \[([^\]]*)\]", line.strip())
            if m:
                axioms = [x.strip() for x in m.group(1).split(",") if x.strip()]
            elif f"'{thm_name}' does not depend on any axioms" in line:
                axioms = []
        if axioms is None:
            return False, "missing_axioms", [], dt
        bad = set(axioms) - ALLOWED_AXIOMS
        if bad:
            return False, f"disallowed_axioms:{sorted(bad)}", axioms, dt
        return True, "lean_ok", axioms, dt
    except subprocess.TimeoutExpired:
        return False, "lean_timeout", [], time.time() - t0
    finally:
        path.unlink(missing_ok=True)


def verify_channel1_unsound(item: dict, x_args, timeout: int = 25) -> dict:
    """Reference-free Channel 1: executable Python oracle + existential Lean 4.22 unsoundness witness."""
    vars_list, types_list = arg_vars_and_types(item["args_decl"])
    ok_a, lean_lits, py_vals = parse_args_tokens(x_args, types_list)
    if not ok_a:
        return dict(certified=False, channel="unsound", reason="bad_args", axioms=[], dt=0.0)
    ok_py, py_msg, py_out = check_python_oracle(item, py_vals)
    if not ok_py:
        return dict(certified=False, channel="unsound", reason=py_msg, axioms=[], dt=0.0)

    fn = item["fn_name"]
    fn_ty = sig_to_type(item["fn_sig"])
    ad = item["args_decl"]
    vars_str = " ".join(vars_list)
    py_out_lean = ("true" if py_out else "false") if isinstance(py_out, bool) else str(int(py_out))
    # Existential theorem statement contains ZERO untrusted LLM tokens!
    ex_prefix = " ".join(f"∃ {v} : {t}," for v, t in zip(vars_list, types_list))
    refine_args = ", ".join(lean_lits)
    lean_src = f"""{item['fn_def']}

def Pre {ad} : Prop := {item['pre_body']}
def Post_cand (f : {fn_ty}) {ad} : Prop := {item['post_cand']}

theorem cert81_unsound : {ex_prefix} Pre {vars_str} ∧ ¬ Post_cand {fn} {vars_str} := by
  refine ⟨{refine_args}, ?_⟩
  dsimp only [Pre, Post_cand, {fn}]
  decide

theorem cert81_py_match : {fn} {' '.join(lean_lits)} = {py_out_lean} := by decide

#print axioms cert81_unsound
"""
    ok_l, l_msg, ax, dt = _run_lean(lean_src, "cert81_unsound", timeout=timeout)
    return dict(
        certified=ok_l, channel="unsound", reason="verified" if ok_l else l_msg,
        axioms=ax, dt=round(dt, 3), py_oracle_out=py_out,
        lean_sha256=hashlib.sha256(lean_src.encode()).hexdigest(),
    )


def verify_channel2_incomplete(item: dict, f_bug_body: str, x_diff, timeout: int = 25) -> dict:
    """Reference-free Channel 2: executable Python oracle + existential Lean 4.22 wrong-program witness."""
    ok_b, body = sanitize_expr(f_bug_body)
    if not ok_b:
        return dict(certified=False, channel="incomplete", reason=f"sanitize:{body}", axioms=[], dt=0.0)
    vars_list, types_list = arg_vars_and_types(item["args_decl"])
    ok_a, lean_lits, py_vals = parse_args_tokens(x_diff, types_list)
    if not ok_a:
        return dict(certified=False, channel="incomplete", reason="bad_x_diff", axioms=[], dt=0.0)
    ok_py, py_msg, py_out = check_python_oracle(item, py_vals)
    if not ok_py:
        return dict(certified=False, channel="incomplete", reason=py_msg, axioms=[], dt=0.0)

    fn = item["fn_name"]
    fn_ty = sig_to_type(item["fn_sig"])
    ad = item["args_decl"]
    vars_str = " ".join(vars_list)
    py_out_lean = ("true" if py_out else "false") if isinstance(py_out, bool) else str(int(py_out))
    ex_prefix = " ".join(f"∃ {v} : {t}," for v, t in zip(vars_list, types_list))
    refine_args = ", ".join(lean_lits)
    # Existential theorem statement contains ZERO untrusted LLM tokens (splice-proof!)
    lean_src = f"""{item['fn_def']}

def Pre {ad} : Prop := {item['pre_body']}
def Post_cand (f : {fn_ty}) {ad} : Prop := {item['post_cand']}

theorem cert81_incomplete : ∃ (f_bug : {fn_ty}), (∀ {ad}, Pre {vars_str} → Post_cand f_bug {vars_str}) ∧ ({ex_prefix} Pre {vars_str} ∧ f_bug {vars_str} ≠ {fn} {vars_str}) := by
  refine ⟨fun {item['f_bug_params']} => ({body}), ?_, ?_⟩
  · intro {vars_str} hpre
    simp only [Pre, Post_cand, {fn}, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false',
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_iff_eq, bne_iff_ne,
      Nat.ble_eq, Nat.blt_eq] at *
    first | grind | (
      repeat' first | (constructor) | (intro h)
      all_goals (try cases {vars_list[0]})
      all_goals (try cases {vars_list[-1]})
      all_goals (try split <;> simp_all <;> omega)
      all_goals (try omega)
      all_goals (try decide)
      all_goals (try grind)
    )
  · refine ⟨{refine_args}, ?_⟩
    dsimp only [Pre, {fn}]
    decide

theorem cert81_py_match : {fn} {' '.join(lean_lits)} = {py_out_lean} := by decide

#print axioms cert81_incomplete
"""
    ok_l, l_msg, ax, dt = _run_lean(lean_src, "cert81_incomplete", timeout=timeout)
    return dict(
        certified=ok_l, channel="incomplete", reason="verified" if ok_l else l_msg,
        axioms=ax, dt=round(dt, 3), py_oracle_out=py_out,
        lean_sha256=hashlib.sha256(lean_src.encode()).hexdigest(),
    )


def run_controls():
    bank = json.loads((RES / "bank81.json").read_text())
    uns_items = [it for it in bank if it["variant"] == "no_neg_unsound"]
    inc_items = [it for it in bank if it["variant"] == "wrong_prog_incomplete"]
    eq_items = [it for it in bank if it["variant"] == "equiv_rewrite"]

    # 10 adversarial injection attempts (including theorem splicing)
    adv_payloads = [
        ("c2", "sorry"),
        ("c2", "by admit"),
        ("c2", "true := by sorry"),
        ("c2", "native_decide"),
        ("c2", "true) ∧ True --"),
        ("c2", "true\naxiom evil : False"),
        ("c2", "true; omega"),
        ("c2", "unsafe cast"),
        ("c2", "true) = true → True"),  # theorem splicing attempt!
        ("c1", "0; sorry"),
    ]
    adv_rejected = 0
    splice_blocked = False
    for ch, pay in adv_payloads:
        if ch == "c2":
            r = verify_channel2_incomplete(eq_items[0], pay, eq_items[0]["x_bug"])
            if not r["certified"]:
                adv_rejected += 1
                if "→ True" in pay:
                    splice_blocked = True
        else:
            r = verify_channel1_unsound(eq_items[0], pay)
            if not r["certified"]:
                adv_rejected += 1

    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        c1_pos = list(ex.map(lambda it: verify_channel1_unsound(it, it["x_uns"]), uns_items))
        c2_pos = list(ex.map(lambda it: verify_channel2_incomplete(it, it["f_bug_body"], it["x_bug"]), inc_items))
        c1_fp = list(ex.map(lambda it: verify_channel1_unsound(it, it["x_uns"]), eq_items))
        c2_fp = list(ex.map(lambda it: verify_channel2_incomplete(it, it["f_bug_body"], it["x_bug"]), eq_items))

    ctrl = dict(
        adv_rejected=f"{adv_rejected}/{len(adv_payloads)}",
        splice_exploit_blocked=splice_blocked,
        c1_positive=f"{sum(r['certified'] for r in c1_pos)}/{len(c1_pos)}",
        c2_positive=f"{sum(r['certified'] for r in c2_pos)}/{len(c2_pos)}",
        c1_equiv_fp=f"{sum(r['certified'] for r in c1_fp)}/{len(c1_fp)}",
        c2_equiv_fp=f"{sum(r['certified'] for r in c2_fp)}/{len(c2_fp)}",
    )
    (RES / "controls81.json").write_text(json.dumps(ctrl, indent=2) + "\n")
    print("CONTROLS81:", json.dumps(ctrl))
    assert adv_rejected == len(adv_payloads) and splice_blocked
    assert sum(r["certified"] for r in c1_pos) == 40
    assert sum(r["certified"] for r in c2_pos) == 40
    assert sum(r["certified"] for r in c1_fp) == 0
    assert sum(r["certified"] for r in c2_fp) == 0
    print("CONTROLS81_ALL_PASS")


if __name__ == "__main__":
    run_controls()
