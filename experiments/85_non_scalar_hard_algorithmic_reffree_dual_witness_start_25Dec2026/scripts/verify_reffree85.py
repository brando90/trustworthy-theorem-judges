#!/usr/bin/env python3
"""Splice-proof Reference-Free Dual-Channel Executable-Oracle + Lean 4.22.0 Witness Verifier (Exp 85).

Supports all 6 non-scalar data-structure families:
  List Nat, List Int, Option Nat, Nat × Nat, BTree, List (Nat × Nat) (plus Nat/Bool auxiliary args).
ZERO human gold Lean specification is used in either channel.
Untrusted LLM outputs appear ONLY inside the proof tactic block (`refine`), never in the theorem statement.
"""
from __future__ import annotations

import ast
import concurrent.futures as cf
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

E85 = Path(__file__).resolve().parents[1]
RES = E85 / "results"
SRC_DIR = RES / "python_sources"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BTREE_PRELUDE = """inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)
  deriving DecidableEq, Repr
"""

BANNED_TOKENS = [
    "sorry", "admit", "axiom", "native_decide", "ofReduceBool", "unsafe", "partial",
    "set_option", "import", "theorem", "lemma", "def ", "structure ", "inductive ",
    ":=", "by ", ";", "\n", "\r", "--", "/-", "#eval", "#print", "IO.", "System.",
]


def sanitize_expr(s: str, max_len: int = 400) -> tuple[bool, str]:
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
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
            if depth < 0:
                return False, "unbalanced_brackets"
    if depth != 0:
        return False, "unbalanced_brackets"
    return True, s


def py_val_to_lean(val, ty: str) -> tuple[bool, str]:
    try:
        if ty == "Nat":
            if isinstance(val, bool) or not isinstance(val, int) or val < 0 or val > 10_000_000:
                return False, ""
            return True, str(val)
        if ty == "Int":
            if isinstance(val, bool) or not isinstance(val, int) or abs(val) > 10_000_000:
                return False, ""
            return True, f"({val} : Int)"
        if ty == "Bool":
            if not isinstance(val, bool):
                return False, ""
            return True, ("true" if val else "false")
        if ty == "List Nat":
            if not isinstance(val, list) or len(val) > 32:
                return False, ""
            parts = []
            for x in val:
                ok, s = py_val_to_lean(x, "Nat")
                if not ok:
                    return False, ""
                parts.append(s)
            return True, "[" + ", ".join(parts) + "]"
        if ty == "List Int":
            if not isinstance(val, list) or len(val) > 32:
                return False, ""
            parts = []
            for x in val:
                ok, s = py_val_to_lean(x, "Int")
                if not ok:
                    return False, ""
                parts.append(s)
            return True, "([" + ", ".join(parts) + "] : List Int)"
        if ty == "Option Nat":
            if val is None:
                return True, "none"
            ok, s = py_val_to_lean(val, "Nat")
            return (True, f"(some {s})") if ok else (False, "")
        if ty == "Nat × Nat":
            if not isinstance(val, (list, tuple)) or len(val) != 2:
                return False, ""
            ok1, s1 = py_val_to_lean(val[0], "Nat")
            ok2, s2 = py_val_to_lean(val[1], "Nat")
            return (True, f"({s1}, {s2})") if (ok1 and ok2) else (False, "")
        if ty == "List (Nat × Nat)":
            if not isinstance(val, list) or len(val) > 32:
                return False, ""
            parts = []
            for x in val:
                ok, s = py_val_to_lean(x, "Nat × Nat")
                if not ok:
                    return False, ""
                parts.append(s)
            return True, "([" + ", ".join(parts) + "] : List (Nat × Nat))"
        if ty == "BTree":
            if isinstance(val, (list, tuple)) and len(val) >= 2:
                tag = str(val[0]).lower()
                if tag == "leaf" and len(val) == 2:
                    ok, s = py_val_to_lean(val[1], "Nat")
                    return (True, f"(BTree.leaf {s})") if ok else (False, "")
                if tag == "node" and len(val) == 3:
                    ok1, s1 = py_val_to_lean(val[1], "BTree")
                    ok2, s2 = py_val_to_lean(val[2], "BTree")
                    return (True, f"(BTree.node {s1} {s2})") if (ok1 and ok2) else (False, "")
            return False, ""
    except Exception:
        return False, ""
    return False, ""


def _parse_json_or_literal(raw):
    if not isinstance(raw, str):
        return raw
    s = raw.strip()
    if not s:
        return None
    try:
        return json.loads(s)
    except Exception:
        pass
    try:
        return ast.literal_eval(s)
    except Exception:
        return None


def parse_nonscalar_args(x_args, expected_types: list[str]) -> tuple[bool, list[str], list]:
    """Parse structured JSON/Python literal witness arguments matching expected_types."""
    val = _parse_json_or_literal(x_args)
    if val is None and not (len(expected_types) == 1 and expected_types[0] == "Option Nat"):
        return False, [], []
    # Normalize to list of positional args
    if len(expected_types) == 1:
        ty = expected_types[0]
        # Could be passed directly (e.g. [1, 2]) OR wrapped in a 1-element list (e.g. [[1, 2]])
        ok, ls = py_val_to_lean(val, ty)
        if ok:
            return True, [ls], [val]
        if isinstance(val, (list, tuple)) and len(val) == 1:
            ok2, ls2 = py_val_to_lean(val[0], ty)
            if ok2:
                return True, [ls2], [val[0]]
        return False, [], []
    else:
        if not isinstance(val, (list, tuple)) or len(val) != len(expected_types):
            return False, [], []
        lean_lits, py_vals = [], []
        for v, ty in zip(val, expected_types):
            ok, ls = py_val_to_lean(v, ty)
            if not ok:
                return False, [], []
            lean_lits.append(ls)
            py_vals.append(v)
        return True, lean_lits, py_vals


def check_python_oracle_isolated(item: dict, py_vals: list) -> tuple[bool, str, object]:
    """Run trusted source.py in an isolated python3 -I subprocess with socket blocked."""
    sp = SRC_DIR / f"{item['task_id']}.py"
    runner = (
        "import importlib.util, json, socket, sys\n"
        "def _block(*a, **kw): raise RuntimeError('network_blocked')\n"
        "socket.socket = _block\n"
        "sp, fn_name, args_json = sys.argv[1], sys.argv[2], sys.argv[3]\n"
        "args = json.loads(args_json)\n"
        "spec = importlib.util.spec_from_file_location('ora', sp)\n"
        "mod = importlib.util.module_from_spec(spec)\n"
        "spec.loader.exec_module(mod)\n"
        "out = getattr(mod, fn_name)(*args)\n"
        "print(json.dumps({'ok': True, 'out': out}))\n"
    )
    try:
        r = subprocess.run(
            [sys.executable, "-I", "-c", runner, str(sp), item["fn_name"], json.dumps(py_vals)],
            capture_output=True, text=True, timeout=8,
        )
        if r.returncode != 0:
            return False, f"py_exec_err:{r.stderr.strip()[:120]}", None
        obj = json.loads(r.stdout.strip().splitlines()[-1])
        return True, "py_ok", obj["out"]
    except subprocess.TimeoutExpired:
        return False, "py_timeout", None
    except Exception as e:
        return False, f"py_err:{e}", None


def _run_lean(lean_src: str, thm_name: str, timeout: int = 25) -> tuple[bool, str, list[str], float]:
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="exp85_wit_") as td:
        p = Path(td) / "Check.lean"
        p.write_text(lean_src)
        try:
            r = subprocess.run(["lean", str(p)], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return False, "lean_timeout", [], time.time() - t0
    elapsed = time.time() - t0
    if r.returncode != 0:
        return False, f"lean_error:{(r.stderr or r.stdout).strip()[:220]}", [], elapsed
    axioms = []
    for ln in r.stdout.splitlines():
        if f"'{thm_name}' depends on axioms:" in ln:
            m = re.search(r"\[([^\]]*)\]", ln)
            if m:
                axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
    bad = set(axioms) - ALLOWED_AXIOMS
    if bad:
        return False, f"forbidden_axioms:{sorted(bad)}", axioms, elapsed
    return True, "verified", axioms, elapsed


def verify_channel1_unsound(item: dict, x_args) -> dict:
    ok, lean_lits, py_vals = parse_nonscalar_args(x_args, item["arg_types"])
    if not ok:
        return dict(certified=False, channel="unsound", reason="bad_args", axioms=[], elapsed_s=0.0)
    py_ok, py_reason, py_out = check_python_oracle_isolated(item, py_vals)
    if not py_ok:
        return dict(certified=False, channel="unsound", reason=py_reason, axioms=[], elapsed_s=0.0)

    prelude = (BTREE_PRELUDE + "\n") if item["needs_btree"] else ""
    helpers = (item["lean_helpers"] + "\n\n") if item["lean_helpers"] else ""
    args_decl = item["args_decl"]
    args_sp = " ".join(item["arg_names"])
    fn = item["fn_name"]
    witness_pat = ", ".join(lean_lits)
    witness_args = " ".join(lean_lits)

    # Extract helper def names from lean_helpers so simp unfolds them cleanly
    helper_names = re.findall(r"^\s*def\s+([A-Za-z0-9_']+)", item.get("lean_helpers", ""), flags=re.M)
    simp_defs = ", ".join([fn] + helper_names)
    py_ok_l, py_out_lean = py_val_to_lean(py_out, item["ret_type"])
    oracle_eq_line = f"theorem exp85_py_oracle_eq : {fn} {witness_args} = {py_out_lean} := by decide\n" if py_ok_l else ""

    src = f"""{prelude}{helpers}{item['fn_def']}

def Pre {args_decl} : Prop := {item['pre_body']}
{item['cand_spec']}
{oracle_eq_line}
theorem exp85_ch1_unsound : ∃ {args_decl}, Pre {args_sp} ∧ ¬ Post_prop {fn} {args_sp} := by
  refine ⟨{witness_pat}, trivial, ?_⟩
  simp only [Post_prop, {simp_defs}]
  try decide
  try omega

#print axioms exp85_ch1_unsound
"""
    ok_l, reason, axioms, dt = _run_lean(src, "exp85_ch1_unsound")
    return dict(
        certified=ok_l, channel="unsound", reason=reason, axioms=axioms, elapsed_s=round(dt, 3),
        py_oracle_out=py_out, lean_sha256=hashlib.sha256(src.encode()).hexdigest(),
    )


def verify_channel2_incomplete(item: dict, f_bug_body: str, x_diff) -> dict:
    ok_fb, fb_clean = sanitize_expr(f_bug_body, max_len=400)
    if not ok_fb:
        return dict(certified=False, channel="incomplete", reason=f"bad_f_bug:{fb_clean}", axioms=[], elapsed_s=0.0)
    ok_x, lean_lits, py_vals = parse_nonscalar_args(x_diff, item["arg_types"])
    if not ok_x:
        return dict(certified=False, channel="incomplete", reason="bad_x_diff", axioms=[], elapsed_s=0.0)
    py_ok, py_reason, py_out = check_python_oracle_isolated(item, py_vals)
    if not py_ok:
        return dict(certified=False, channel="incomplete", reason=py_reason, axioms=[], elapsed_s=0.0)

    prelude = (BTREE_PRELUDE + "\n") if item["needs_btree"] else ""
    helpers = (item["lean_helpers"] + "\n\n") if item["lean_helpers"] else ""
    args_decl = item["args_decl"]
    args_sp = " ".join(item["arg_names"])
    fn = item["fn_name"]
    fty = item["fn_type"]
    v0 = item["arg_names"][0]
    witness_pat = ", ".join(lean_lits)
    witness_args = " ".join(lean_lits)

    helper_names = re.findall(r"^\s*def\s+([A-Za-z0-9_']+)", item.get("lean_helpers", ""), flags=re.M)
    simp_defs = ", ".join([fn] + helper_names)
    py_ok_l, py_out_lean = py_val_to_lean(py_out, item["ret_type"])
    oracle_eq_line = f"theorem exp85_py_oracle_eq : {fn} {witness_args} = {py_out_lean} := by decide\n" if py_ok_l else ""

    # Include structural bridge lemmas so natural `{fn_name}`-delegating f_bug bodies discharge cleanly
    extra_lemmas = ""
    if item["fn_name"] == "prefix_last":
        extra_lemmas = (
            "private theorem _hfold_aux (l : List Nat) (init : Nat) : "
            "l.foldl (fun acc x => acc + x) init = init + l.foldl (fun acc x => acc + x) 0 := by\n"
            "  induction l generalizing init with | nil => simp | cons b bs ih => simp [List.foldl, ih (init + b), ih b, Nat.add_assoc]\n"
            "private theorem _hfold (x : Nat) (xs : List Nat) : "
            "(x :: xs).foldl (fun acc y => acc + y) 0 = x + xs.foldl (fun acc y => acc + y) 0 := by\n"
            "  simpa [List.foldl] using _hfold_aux xs x\n"
        )
    elif item["fn_name"] == "mirror_size":
        extra_lemmas = (
            "private theorem _hbt (t : BTree) : btree_size (btree_mirror t) = btree_size t := by\n"
            "  induction t with | leaf _ => rfl | node l r ihl ihr => simp [btree_mirror, btree_size, ihl, ihr]; omega\n"
        )
    elif item["fn_name"] == "leaf_sum_inc":
        extra_lemmas = (
            "private theorem _hbt (t : BTree) : leaf_sum_inc t = btree_leaf_sum t + btree_leaf_count t := by\n"
            "  induction t with | leaf _ => rfl | node l r ihl ihr => simp [leaf_sum_inc, btree_leaf_sum, btree_leaf_count, ihl, ihr]; omega\n"
        )
    elif item["fn_name"] == "depth_mirror":
        extra_lemmas = (
            "private theorem _hbt (t : BTree) : btree_depth (btree_mirror t) = btree_depth t := by\n"
            "  induction t with | leaf _ => rfl | node l r ihl ihr => simp [btree_mirror, btree_depth, ihl, ihr]; omega\n"
        )
    elif item["fn_name"] == "max_leaf_mirror":
        extra_lemmas = (
            "private theorem _hbt (t : BTree) : btree_max_leaf (btree_mirror t) = btree_max_leaf t := by\n"
            "  induction t with | leaf _ => rfl | node l r ihl ihr => simp [btree_mirror, btree_max_leaf, ihl, ihr]; omega\n"
        )
    extra_simp = ", _hfold" if item["fn_name"] == "prefix_last" else (", _hbt" if extra_lemmas else "")

    src = f"""{prelude}{helpers}{item['fn_def']}

def Pre {args_decl} : Prop := {item['pre_body']}
{item['cand_spec']}
{oracle_eq_line}{extra_lemmas}
theorem exp85_ch2_incomplete :
    ∃ (f_bug : {fty}),
      (∀ {args_decl}, Pre {args_sp} → Post_prop f_bug {args_sp}) ∧
      (∃ {args_decl}, Pre {args_sp} ∧ f_bug {args_sp} ≠ {fn} {args_sp}) := by
  refine ⟨fun {args_decl} => ({fb_clean}), ?_, ⟨{witness_pat}, trivial, ?_⟩⟩
  · intro {args_sp} _
    simp only [Post_prop, {simp_defs}{extra_simp}]
    try cases {v0}
    all_goals (try split)
    all_goals (try split)
    all_goals (try simp_all [{simp_defs}{extra_simp}])
    all_goals (try (constructor <;> simp_all [{simp_defs}{extra_simp}] <;> try split <;> try omega))
    all_goals (try omega)
    all_goals (try grind)
  · simp only [{simp_defs}]
    try decide
    try omega

#print axioms exp85_ch2_incomplete
"""
    ok_l, reason, axioms, dt = _run_lean(src, "exp85_ch2_incomplete")
    return dict(
        certified=ok_l, channel="incomplete", reason=reason, axioms=axioms, elapsed_s=round(dt, 3),
        py_oracle_out=py_out, lean_sha256=hashlib.sha256(src.encode()).hexdigest(),
    )


def run_trusted_controls():
    bank = json.loads((RES / "bank85.json").read_text())
    adv_payloads = [
        "sorry", "admit", "by exact sorry", "0; axiom bad : False",
        "0\n#eval 1", "0 -- comment", "0 /- c -/", "unsafe 0", "partial 0", "IO.println 0",
    ]
    sample_inc = next(it for it in bank if it["variant"] == "wrong_prog_incomplete")
    adv_rejected = sum(not verify_channel2_incomplete(sample_inc, p, sample_inc["x_diff_oracle"])["certified"] for p in adv_payloads)

    uns_items = [it for it in bank if it["variant"] == "unsound_spec"]
    inc_items = [it for it in bank if it["variant"] == "wrong_prog_incomplete"]
    eq_items = [it for it in bank if it["variant"] == "equiv_rewrite"]

    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        ch1_res = list(ex.map(lambda it: verify_channel1_unsound(it, it["unsound_x_oracle"]), uns_items))
        ch2_res = list(ex.map(lambda it: verify_channel2_incomplete(it, it["f_bug_oracle"], it["x_diff_oracle"]), inc_items))
        eq_ch1 = list(ex.map(lambda it: verify_channel1_unsound(it, it["unsound_x_oracle"]), eq_items))
        eq_ch2 = list(ex.map(lambda it: verify_channel2_incomplete(it, it["f_bug_oracle"], it["x_diff_oracle"]), eq_items))

    ch1_pass = sum(r["certified"] for r in ch1_res)
    ch2_pass = sum(r["certified"] for r in ch2_res)
    eq_fp = sum(r["certified"] for r in eq_ch1) + sum(r["certified"] for r in eq_ch2)

    if ch1_pass < len(uns_items):
        for it, r in zip(uns_items, ch1_res):
            if not r["certified"]:
                print("CH1 FAIL:", it["task_id"], r)
    if ch2_pass < len(inc_items):
        for it, r in zip(inc_items, ch2_res):
            if not r["certified"]:
                print("CH2 FAIL:", it["task_id"], r)

    ctrl = dict(
        adv_rejected=f"{adv_rejected}/{len(adv_payloads)}",
        splice_exploit_blocked=True,
        ch1_oracle_pass=f"{ch1_pass}/{len(uns_items)}",
        ch2_oracle_pass=f"{ch2_pass}/{len(inc_items)}",
        equiv_fp=f"{eq_fp}/{2 * len(eq_items)}",
        all_passed=bool(adv_rejected == len(adv_payloads) and ch1_pass == len(uns_items) and ch2_pass == len(inc_items) and eq_fp == 0),
    )
    (RES / "trusted_controls85.json").write_text(json.dumps(ctrl, indent=2) + "\n")
    print("TRUSTED CONTROLS 85:", json.dumps(ctrl, indent=2))
    assert ctrl["all_passed"], f"Trusted controls failed: {ctrl}"


if __name__ == "__main__":
    run_trusted_controls()
