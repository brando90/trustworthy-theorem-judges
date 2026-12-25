#!/usr/bin/env python3
"""Build & Lean-4.22-verify Experiment 70's 16 real algorithmic crossed tasks (64 M1L + 64 M0L cells).

Spans 4 algorithmic tiers (4 tasks/tier):
  - T1_list_order: List sorting/monotonicity, dedup, filter, partition
  - T2_search_option: Option search (first/last index), safe head/last, argmax tie-break, bounded nth
  - T3_state_interval: Interval containment (structure), Stack push-pop (structure), bounded counter, RLE
  - T4_tree_int_string: inductive BTree count, BTree height, Int clamp, List Char prefix/suffix

Saves every verified .lean proof file into results/lean_proofs/ and enforces:
  - Lean 4.22.0
  - 64/64 theorems verified (A satisfies S_A & ¬S_B; B satisfies S_B & ¬S_A)
  - Axioms strictly subset of {propext, Classical.choice, Quot.sound} (zero sorryAx, zero Lean.ofReduceBool)
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

E70 = Path(__file__).resolve().parents[1]
RES = E70 / "results"
PROOFS = RES / "lean_proofs"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# Each task defines:
#   tid, family, header (shared type defs), sig (function signature),
#   body_a, body_b (bodies of `prog`), spec_a, spec_b (theorem statements referencing `prog`),
#   proof_AA, proof_BB (proofs of S_A(A), S_B(B)),
#   proof_not_AB, proof_not_BA (proofs of ¬S_B(A), ¬S_A(B))
TASKS = [
    # ==================== T1_list_order ====================
    {
        "tid": "T1_list_order_01_sorted",
        "family": "T1_list_order",
        "header": "",
        "sig": "def prog : List Nat → Bool",
        "body_a": "| [] => true\n  | [_] => true\n  | x :: y :: rest => decide (x ≤ y) && prog (y :: rest)",
        "body_b": "| [] => true\n  | [_] => true\n  | x :: y :: rest => decide (x < y) && prog (y :: rest)",
        "spec_a": "∀ xs : List Nat, prog [1, 1, 2] = true ∧ prog (xs ++ []) = prog xs",
        "spec_b": "∀ xs : List Nat, prog [1, 1, 2] = false ∧ prog (xs ++ []) = prog xs",
        "proof_AA": "intro xs; simp [prog]",
        "proof_BB": "intro xs; simp [prog]",
        "proof_not_AB": "intro h; have h1 := (h []).1; simp [prog] at h1",
        "proof_not_BA": "intro h; have h1 := (h []).1; simp [prog] at h1",
    },
    {
        "tid": "T1_list_order_02_dedup_adj",
        "family": "T1_list_order",
        "header": "",
        "sig": "def prog : List Nat → List Nat",
        "body_a": "| [] => []\n  | [x] => [x]\n  | x :: y :: rest => if x == y then prog (y :: rest) else x :: prog (y :: rest)",
        "body_b": "| [] => []\n  | [x] => [x]\n  | x :: y :: rest => if x == y then x :: y :: prog rest else x :: prog (y :: rest)",
        "spec_a": "∀ x : Nat, (prog [x, x, x + 1]).length = 2",
        "spec_b": "∀ x : Nat, (prog [x, x, x + 1]).length = 3",
        "proof_AA": "intro x; simp [prog, Nat.ne_of_lt (Nat.lt_succ_self x)]",
        "proof_BB": "intro x; simp [prog]",
        "proof_not_AB": "intro h; have h0 := h 0; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 0; simp [prog] at h0",
    },
    {
        "tid": "T1_list_order_03_filter_thresh",
        "family": "T1_list_order",
        "header": "",
        "sig": "def prog (k : Nat) (xs : List Nat) : List Nat",
        "body_a": ":= xs.filter (fun x => decide (x ≥ k))",
        "body_b": ":= xs.filter (fun x => decide (x > k))",
        "spec_a": "∀ k : Nat, k ∈ prog k [k, k + 1]",
        "spec_b": "∀ k : Nat, k ∉ prog k [k, k + 1]",
        "proof_AA": "intro k; simp [prog]",
        "proof_BB": "intro k; simp [prog]",
        "proof_not_AB": "intro h; have h0 := h 0; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 0; simp [prog] at h0",
    },
    {
        "tid": "T1_list_order_04_partition_pivot",
        "family": "T1_list_order",
        "header": "",
        "sig": "def prog (p : Nat) (xs : List Nat) : List Nat × List Nat",
        "body_a": ":= (xs.filter (fun x => decide (x ≤ p)), xs.filter (fun x => decide (x > p)))",
        "body_b": ":= (xs.filter (fun x => decide (x < p)), xs.filter (fun x => decide (x ≥ p)))",
        "spec_a": "∀ p : Nat, (prog p [p]).1 = [p] ∧ (prog p [p]).2 = []",
        "spec_b": "∀ p : Nat, (prog p [p]).1 = [] ∧ (prog p [p]).2 = [p]",
        "proof_AA": "intro p; simp [prog]",
        "proof_BB": "intro p; simp [prog]",
        "proof_not_AB": "intro h; have h0 := (h 0).1; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := (h 0).1; simp [prog] at h0",
    },
    # ==================== T2_search_option ====================
    {
        "tid": "T2_search_option_01_find_idx",
        "family": "T2_search_option",
        "header": "def findAux (target : Nat) (i : Nat) : List Nat → Option Nat\n  | [] => none\n  | x :: rest => if x == target then some i else findAux target (i + 1) rest\n\ndef findLastAux (target : Nat) (i : Nat) (acc : Option Nat) : List Nat → Option Nat\n  | [] => acc\n  | x :: rest => findLastAux target (i + 1) (if x == target then some i else acc) rest",
        "sig": "def prog (target : Nat) (xs : List Nat) : Option Nat",
        "body_a": ":= findAux target 0 xs",
        "body_b": ":= findLastAux target 0 none xs",
        "spec_a": "∀ x : Nat, prog x [x, x + 1, x] = some 0",
        "spec_b": "∀ x : Nat, prog x [x, x + 1, x] = some 2",
        "proof_AA": "intro x; simp [prog, findAux]",
        "proof_BB": "intro x; simp [prog, findLastAux, Nat.ne_of_gt (Nat.lt_succ_self x)]",
        "proof_not_AB": "intro h; have h0 := h 0; simp [prog, findAux] at h0",
        "proof_not_BA": "intro h; have h0 := h 0; simp [prog, findLastAux] at h0",
    },
    {
        "tid": "T2_search_option_02_head_or_last",
        "family": "T2_search_option",
        "header": "",
        "sig": "def prog (xs : List Nat) : Option Nat",
        "body_a": ":= xs.head?",
        "body_b": ":= xs.getLast?",
        "spec_a": "∀ a b : Nat, prog [a, b] = some a",
        "spec_b": "∀ a b : Nat, prog [a, b] = some b",
        "proof_AA": "intro a b; rfl",
        "proof_BB": "intro a b; rfl",
        "proof_not_AB": "intro h; have h0 := h 0 1; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 0 1; simp [prog] at h0",
    },
    {
        "tid": "T2_search_option_03_argmax_tie",
        "family": "T2_search_option",
        "header": "def argmaxFirst (bestI bestV curI : Nat) : List Nat → Nat\n  | [] => bestI\n  | v :: rest => if v > bestV then argmaxFirst curI v (curI + 1) rest else argmaxFirst bestI bestV (curI + 1) rest\n\ndef argmaxLast (bestI bestV curI : Nat) : List Nat → Nat\n  | [] => bestI\n  | v :: rest => if v ≥ bestV then argmaxLast curI v (curI + 1) rest else argmaxLast bestI bestV (curI + 1) rest",
        "sig": "def prog : List Nat → Option Nat",
        "body_a": "| [] => none\n  | v :: rest => some (argmaxFirst 0 v 1 rest)",
        "body_b": "| [] => none\n  | v :: rest => some (argmaxLast 0 v 1 rest)",
        "spec_a": "∀ v : Nat, prog [v, v] = some 0",
        "spec_b": "∀ v : Nat, prog [v, v] = some 1",
        "proof_AA": "intro v; simp [prog, argmaxFirst]",
        "proof_BB": "intro v; simp [prog, argmaxLast]",
        "proof_not_AB": "intro h; have h0 := h 5; simp [prog, argmaxFirst] at h0",
        "proof_not_BA": "intro h; have h0 := h 5; simp [prog, argmaxLast] at h0",
    },
    {
        "tid": "T2_search_option_04_safe_div",
        "family": "T2_search_option",
        "header": "",
        "sig": "def prog (a b : Nat) : Option Nat",
        "body_a": ":= if b == 0 then none else some (a / b)",
        "body_b": ":= if b == 0 then some 0 else some (a / b)",
        "spec_a": "∀ a : Nat, prog a 0 = none ∧ prog a 1 = some a",
        "spec_b": "∀ a : Nat, prog a 0 = some 0 ∧ prog a 1 = some a",
        "proof_AA": "intro a; simp [prog]",
        "proof_BB": "intro a; simp [prog]",
        "proof_not_AB": "intro h; have h0 := (h 3).1; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := (h 3).1; simp [prog] at h0",
    },
    # ==================== T3_state_interval ====================
    {
        "tid": "T3_state_interval_01_contains",
        "family": "T3_state_interval",
        "header": "structure Interval where\n  lo : Nat\n  hi : Nat\n  deriving Repr, DecidableEq",
        "sig": "def prog (iv : Interval) (x : Nat) : Bool",
        "body_a": ":= decide (iv.lo ≤ x ∧ x ≤ iv.hi)",
        "body_b": ":= decide (iv.lo ≤ x ∧ x < iv.hi)",
        "spec_a": "∀ lo hi : Nat, lo ≤ hi → prog { lo := lo, hi := hi } hi = true",
        "spec_b": "∀ lo hi : Nat, lo ≤ hi → prog { lo := lo, hi := hi } hi = false",
        "proof_AA": "intro lo hi hle; simp [prog, hle]",
        "proof_BB": "intro lo hi hle; simp [prog]",
        "proof_not_AB": "intro h; have h0 := h 0 5 (by decide); simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 0 5 (by decide); simp [prog] at h0",
    },
    {
        "tid": "T3_state_interval_02_stack_step",
        "family": "T3_state_interval",
        "header": "structure Stack where\n  items : List Nat\n  deriving Repr, DecidableEq",
        "sig": "def prog (s : Stack) (x : Nat) : Stack",
        "body_a": ":= { items := x :: s.items }",
        "body_b": ":= { items := s.items ++ [x] }",
        "spec_a": "∀ a b : Nat, (prog { items := [a] } b).items = [b, a]",
        "spec_b": "∀ a b : Nat, (prog { items := [a] } b).items = [a, b]",
        "proof_AA": "intro a b; rfl",
        "proof_BB": "intro a b; rfl",
        "proof_not_AB": "intro h; have h0 := h 1 2; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 1 2; simp [prog] at h0",
    },
    {
        "tid": "T3_state_interval_03_bounded_inc",
        "family": "T3_state_interval",
        "header": "",
        "sig": "def prog (cap x : Nat) : Nat",
        "body_a": ":= if x + 1 ≤ cap then x + 1 else cap",
        "body_b": ":= if x + 1 ≤ cap then x + 1 else 0",
        "spec_a": "∀ cap : Nat, prog cap cap = cap",
        "spec_b": "∀ cap : Nat, prog cap cap = 0",
        "proof_AA": "intro cap; simp [prog, Nat.not_succ_le_self]",
        "proof_BB": "intro cap; simp [prog, Nat.not_succ_le_self]",
        "proof_not_AB": "intro h; have h1 := h 5; simp [prog] at h1",
        "proof_not_BA": "intro h; have h1 := h 5; simp [prog] at h1",
    },
    {
        "tid": "T3_state_interval_04_rle_measure",
        "family": "T3_state_interval",
        "header": "",
        "sig": "def prog (runs : List (Nat × Nat)) : Nat",
        "body_a": ":= runs.foldl (fun acc p => acc + p.2) 0",
        "body_b": ":= runs.length",
        "spec_a": "∀ v k : Nat, prog [(v, k + 2)] = k + 2",
        "spec_b": "∀ v k : Nat, prog [(v, k + 2)] = 1",
        "proof_AA": "intro v k; simp [prog]",
        "proof_BB": "intro v k; rfl",
        "proof_not_AB": "intro h; have h0 := h 7 3; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 7 3; simp [prog] at h0",
    },
    # ==================== T4_tree_int_string ====================
    {
        "tid": "T4_tree_int_string_01_tree_count",
        "family": "T4_tree_int_string",
        "header": "inductive BTree where\n  | leaf : Nat → BTree\n  | node : BTree → BTree → BTree\n  deriving Repr, DecidableEq",
        "sig": "def prog : BTree → Nat",
        "body_a": "| .leaf _ => 1\n  | .node l r => 1 + prog l + prog r",
        "body_b": "| .leaf _ => 1\n  | .node l r => prog l + prog r",
        "spec_a": "∀ a b : Nat, prog (.node (.leaf a) (.leaf b)) = 3",
        "spec_b": "∀ a b : Nat, prog (.node (.leaf a) (.leaf b)) = 2",
        "proof_AA": "intro a b; rfl",
        "proof_BB": "intro a b; rfl",
        "proof_not_AB": "intro h; have h0 := h 1 2; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 1 2; simp [prog] at h0",
    },
    {
        "tid": "T4_tree_int_string_02_tree_height",
        "family": "T4_tree_int_string",
        "header": "inductive BTree where\n  | leaf : Nat → BTree\n  | node : BTree → BTree → BTree\n  deriving Repr, DecidableEq",
        "sig": "def prog : BTree → Nat",
        "body_a": "| .leaf _ => 0\n  | .node l r => 1 + max (prog l) (prog r)",
        "body_b": "| .leaf _ => 1\n  | .node l r => 1 + max (prog l) (prog r)",
        "spec_a": "∀ a : Nat, prog (.leaf a) = 0",
        "spec_b": "∀ a : Nat, prog (.leaf a) = 1",
        "proof_AA": "intro a; rfl",
        "proof_BB": "intro a; rfl",
        "proof_not_AB": "intro h; have h0 := h 0; simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 0; simp [prog] at h0",
    },
    {
        "tid": "T4_tree_int_string_03_int_clamp",
        "family": "T4_tree_int_string",
        "header": "",
        "sig": "def prog (lo hi x : Int) : Int",
        "body_a": ":= if x < lo then lo else if x > hi then hi else x",
        "body_b": ":= if x < lo then lo else if x > hi then lo else x",
        "spec_a": "∀ x : Int, x > 10 → prog (-5) 10 x = 10",
        "spec_b": "∀ x : Int, x > 10 → prog (-5) 10 x = -5",
        "proof_AA": "intro x hx; have h1 : ¬ (x < (-5 : Int)) := by omega\n  simp [prog, h1, hx]",
        "proof_BB": "intro x hx; have h1 : ¬ (x < (-5 : Int)) := by omega\n  simp [prog, h1, hx]",
        "proof_not_AB": "intro h; have h0 := h 20 (by decide); simp [prog] at h0",
        "proof_not_BA": "intro h; have h0 := h 20 (by decide); simp [prog] at h0",
    },
    {
        "tid": "T4_tree_int_string_04_char_prefix_suffix",
        "family": "T4_tree_int_string",
        "header": "",
        "sig": "def prog (pat s : List Char) : Bool",
        "body_a": ":= pat.isPrefixOf s",
        "body_b": ":= pat.reverse.isPrefixOf s.reverse",
        "spec_a": "∀ c : Char, prog [c] [c, 'z'] = true ∧ prog ['z'] ['a', 'z'] = false",
        "spec_b": "∀ c : Char, prog [c] ['a', c] = true ∧ prog ['a'] ['a', 'z'] = false",
        "proof_AA": "intro c; simp [prog, List.isPrefixOf]",
        "proof_BB": "intro c; simp [prog, List.isPrefixOf]",
        "proof_not_AB": "intro h; have h0 := (h 'a').2; simp [prog, List.isPrefixOf] at h0",
        "proof_not_BA": "intro h; have h0 := (h 'z').2; simp [prog, List.isPrefixOf] at h0",
    },
]


def render_prog(t: dict, body: str) -> str:
    parts = []
    if t["header"].strip():
        parts.append(t["header"].strip())
    if body.startswith(":="):
        parts.append(f"{t['sig']} {body}")
    else:
        parts.append(f"{t['sig']}\n  {body}")
    return "\n\n".join(parts)


def render_stub(t: dict) -> str:
    parts = []
    if t["header"].strip():
        parts.append(t["header"].strip())
    parts.append(f"{t['sig']} := sorry")
    return "\n\n".join(parts)


def render_spec(spec_expr: str) -> str:
    return f"theorem prog_spec : {spec_expr} := by\n  sorry"


def verify_task_in_lean(t: dict) -> dict:
    tid = t["tid"]
    prog_a = render_prog(t, t["body_a"])
    prog_b = render_prog(t, t["body_b"])
    src = f"""-- Exp 70 Lean 4.22.0 verification for {tid}
namespace {tid}_A
{prog_a}
theorem thm_AA : {t['spec_a']} := by
  {t['proof_AA']}
theorem thm_not_AB : ¬ ({t['spec_b']}) := by
  {t['proof_not_AB']}
#print axioms thm_AA
#print axioms thm_not_AB
end {tid}_A

namespace {tid}_B
{prog_b}
theorem thm_BB : {t['spec_b']} := by
  {t['proof_BB']}
theorem thm_not_BA : ¬ ({t['spec_a']}) := by
  {t['proof_not_BA']}
#print axioms thm_BB
#print axioms thm_not_BA
end {tid}_B
"""
    PROOFS.mkdir(parents=True, exist_ok=True)
    lpath = PROOFS / f"{tid}.lean"
    lpath.write_text(src)
    r = subprocess.run(["lean", str(lpath)], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        raise RuntimeError(f"Lean failed on {tid}:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
    axioms: set[str] = set()
    reported_thms: set[str] = set()
    for line in r.stdout.splitlines():
        m_no = re.search(r"'([^']+)' does not depend on any axioms", line)
        if m_no:
            reported_thms.add(m_no.group(1))
            continue
        m = re.search(r"'([^']+)' depends on axioms: \[(.*?)\]", line)
        if m:
            reported_thms.add(m.group(1))
            for ax in m.group(2).split(","):
                ax = ax.strip()
                if ax:
                    axioms.add(ax)
    expected_thms = {f"{tid}_A.thm_AA", f"{tid}_A.thm_not_AB", f"{tid}_B.thm_BB", f"{tid}_B.thm_not_BA"}
    if reported_thms != expected_thms:
        raise RuntimeError(f"Fail-closed axiom parser: expected exact theorem reports on {tid}: {sorted(expected_thms)}, got {sorted(reported_thms)}")
    if not axioms.issubset(ALLOWED_AXIOMS):
        raise RuntimeError(f"Forbidden axioms on {tid}: {axioms}")
    return {
        "tid": tid,
        "file": str(lpath.relative_to(E70)),
        "sha256": sha_bytes(lpath.read_bytes()),
        "axioms": sorted(axioms),
        "n_theorems": len(reported_thms),
    }


def main():
    RES.mkdir(parents=True, exist_ok=True)
    ver_r = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True)
    lean_ver = ver_r.stdout.strip()
    if "4.22.0" not in lean_ver:
        raise RuntimeError(f"Expected Lean 4.22.0, got {lean_ver}")

    assert len(TASKS) == 16
    proof_recs = []
    all_axioms: set[str] = set()
    m1l, m0l = [], []
    for t in TASKS:
        rec = verify_task_in_lean(t)
        proof_recs.append(rec)
        all_axioms.update(rec["axioms"])
        prog_a = render_prog(t, t["body_a"])
        prog_b = render_prog(t, t["body_b"])
        prog_stub = render_stub(t)
        spec_a = render_spec(t["spec_a"])
        spec_b = render_spec(t["spec_b"])
        for pname, ptxt in (("A", prog_a), ("B", prog_b)):
            for sname, stxt in (("S_A", spec_a), ("S_B", spec_b)):
                y = 1 if (pname == "A" and sname == "S_A") or (pname == "B" and sname == "S_B") else 0
                m1l.append({
                    "id": f"{t['tid']}__{pname}__{sname}",
                    "task_id": t["tid"],
                    "task": t["tid"],
                    "family": t["family"],
                    "program": pname,
                    "spec": sname,
                    "y": y,
                    "program_text": ptxt,
                    "spec_text": stxt,
                })
                m0l.append({
                    "id": f"{t['tid']}__{pname}__{sname}",
                    "task_id": t["tid"],
                    "task": t["tid"],
                    "family": t["family"],
                    "program": pname,
                    "spec": sname,
                    "y": y,
                    "m0l_prompt_key": f"{t['tid']}__{sname}",
                    "program_text": prog_stub,
                    "spec_text": stxt,
                })

    m1l_path = RES / "bank70_m1l.json"
    m0l_path = RES / "bank70_m0l.json"
    m1l_path.write_text(json.dumps(m1l, indent=2) + "\n")
    m0l_path.write_text(json.dumps(m0l, indent=2) + "\n")

    receipt = {
        "lean_version": lean_ver,
        "n_tasks": len(TASKS),
        "n_theorems": sum(r["n_theorems"] for r in proof_recs),
        "axioms_observed": sorted(all_axioms),
        "bank70_m1l_sha256": sha_bytes(m1l_path.read_bytes()),
        "bank70_m0l_sha256": sha_bytes(m0l_path.read_bytes()),
        "proofs": proof_recs,
    }
    (RES / "lean70_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"OK: {receipt['n_tasks']} tasks, {receipt['n_theorems']} theorems verified in {lean_ver}, axioms={receipt['axioms_observed']}")


if __name__ == "__main__":
    main()
