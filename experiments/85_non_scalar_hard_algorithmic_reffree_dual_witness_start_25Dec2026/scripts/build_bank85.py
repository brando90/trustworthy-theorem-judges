#!/usr/bin/env python3
"""Build Experiment 85: N=30 genuinely non-scalar algorithmic tasks across 6 data-structure families.

Families (5 tasks each = 30 tasks, 90 items):
  1. list_nat   (List Nat)
  2. list_int   (List Int)
  3. option_nat (Option Nat / List Nat -> Option Nat)
  4. prod_state (Nat × Nat stateful/interval transitions)
  5. btree_alg  (Algebraic BTree recursive structures)
  6. list_pair  (List (Nat × Nat) RLE / intervals / key-value)

Every task is verified by:
  - >= 100 Python-vs-Lean differential checks (>= 3,000 total, 0 divergences)
  - 7 core Lean 4.22.0 theorems (210/210 total, standard axioms only, 0 sorry, 0 ofReduceBool)
  - 18-feature gold-free Outer-LOTO lexical cue gate (LogReg & RF AUROC <= 0.65, RPS >= 0.19)
"""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import json
import random
import re
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import roc_auc_score
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler

E85 = Path(__file__).resolve().parents[1]
RES = E85 / "results"
PROOFS_DIR = RES / "lean_proofs"
SRC_DIR = RES / "python_sources"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BTREE_PRELUDE = """inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)
  deriving DecidableEq, Repr
"""

BTREE_PY_PRELUDE = """
def btree_size(t):
    if t[0] == "leaf":
        return 1
    return 1 + btree_size(t[1]) + btree_size(t[2])

def btree_mirror(t):
    if t[0] == "leaf":
        return t
    return ("node", btree_mirror(t[2]), btree_mirror(t[1]))

def btree_leaf_sum(t):
    if t[0] == "leaf":
        return t[1]
    return btree_leaf_sum(t[1]) + btree_leaf_sum(t[2])

def btree_leaf_count(t):
    if t[0] == "leaf":
        return 1
    return btree_leaf_count(t[1]) + btree_leaf_count(t[2])

def btree_depth(t):
    if t[0] == "leaf":
        return 1
    return 1 + max(btree_depth(t[1]), btree_depth(t[2]))

def btree_max_leaf(t):
    if t[0] == "leaf":
        return t[1]
    return max(btree_max_leaf(t[1]), btree_max_leaf(t[2]))
"""


def py_val_to_lean(val, ty: str) -> str:
    if ty == "Nat":
        return str(int(val))
    if ty == "Int":
        v = int(val)
        return f"({v} : Int)" if v < 0 else f"({v} : Int)"
    if ty == "Bool":
        return "true" if val else "false"
    if ty == "List Nat":
        return "[" + ", ".join(str(int(x)) for x in val) + "]"
    if ty == "List Int":
        return "([" + ", ".join(f"({int(x)} : Int)" for x in val) + "] : List Int)"
    if ty == "Option Nat":
        return "none" if val is None else f"(some {int(val)})"
    if ty == "Nat × Nat":
        return f"({int(val[0])}, {int(val[1])})"
    if ty == "List (Nat × Nat)":
        return "([" + ", ".join(f"({int(a)}, {int(b)})" for a, b in val) + "] : List (Nat × Nat))"
    if ty == "BTree":
        if val[0] == "leaf":
            return f"(BTree.leaf {int(val[1])})"
        return f"(BTree.node {py_val_to_lean(val[1], 'BTree')} {py_val_to_lean(val[2], 'BTree')})"
    raise ValueError(f"Unsupported type: {ty}")


def parse_lean_eval(out: str, ty: str):
    s = out.strip()
    if ty == "Nat":
        return int(s)
    if ty == "Int":
        return int(s)
    if ty == "Bool":
        return s == "true"
    if ty == "Option Nat":
        if s == "none":
            return None
        m = re.fullmatch(r"some\s+(\d+)", s)
        assert m, f"Bad Option Nat: {s}"
        return int(m.group(1))
    if ty == "Nat × Nat":
        m = re.fullmatch(r"\((\d+),\s*(\d+)\)", s)
        assert m, f"Bad Nat×Nat: {s}"
        return (int(m.group(1)), int(m.group(2)))
    if ty == "List Nat":
        return json.loads(s)
    if ty == "List Int":
        return json.loads(s)
    raise ValueError(f"Unsupported ret type: {ty}")


def gen_test_inputs(arg_types: list[str], seed: int, n: int = 110) -> list[tuple]:
    rng = random.Random(seed)

    def rand_val(ty: str, idx: int):
        if ty == "Nat":
            edges = [0, 1, 2, 3, 5, 10, 15]
            return edges[idx] if idx < len(edges) else rng.randint(0, 20)
        if ty == "Int":
            edges = [0, -1, 1, -5, 5, -8, 8]
            return edges[idx] if idx < len(edges) else rng.randint(-12, 12)
        if ty == "Bool":
            return (idx % 2 == 0) if idx < 4 else rng.choice([True, False])
        if ty == "List Nat":
            edges = [[], [0], [1], [2, 2], [3, 1, 4], [1, 2, 3, 4], [5, 5, 2, 7, 1]]
            return edges[idx] if idx < len(edges) else [rng.randint(0, 12) for _ in range(rng.randint(0, 6))]
        if ty == "List Int":
            edges = [[], [0], [-3], [4, -4], [-7, 2, 9], [1, -2, 3, -4], [-6, -1, 0, 6]]
            return edges[idx] if idx < len(edges) else [rng.randint(-10, 10) for _ in range(rng.randint(0, 6))]
        if ty == "Option Nat":
            edges = [None, 0, 1, 5, None, 10]
            return edges[idx] if idx < len(edges) else (None if rng.random() < 0.35 else rng.randint(0, 15))
        if ty == "Nat × Nat":
            edges = [(0, 0), (0, 5), (5, 0), (3, 3), (9, 2), (10, 4), (12, 1)]
            return edges[idx] if idx < len(edges) else (rng.randint(0, 15), rng.randint(0, 15))
        if ty == "List (Nat × Nat)":
            edges = [[], [(0, 0)], [(2, 5)], [(5, 2), (1, 4)], [(3, 3), (3, 7), (1, 0)]]
            return edges[idx] if idx < len(edges) else [(rng.randint(0, 10), rng.randint(0, 10)) for _ in range(rng.randint(0, 5))]
        if ty == "BTree":
            edges = [
                ("leaf", 0),
                ("leaf", 5),
                ("node", ("leaf", 1), ("leaf", 2)),
                ("node", ("node", ("leaf", 3), ("leaf", 1)), ("leaf", 4)),
                ("node", ("leaf", 2), ("node", ("leaf", 7), ("leaf", 0))),
            ]
            if idx < len(edges):
                return edges[idx]
            def mk(d):
                if d <= 0 or rng.random() < 0.45:
                    return ("leaf", rng.randint(0, 12))
                return ("node", mk(d - 1), mk(d - 1))
            return mk(3)
        raise ValueError(ty)

    return [tuple(rand_val(ty, i) for ty in arg_types) for i in range(n)]


def make_specs() -> list[dict]:
    """Return 30 rich non-scalar task specifications across 6 families."""
    tasks = []

    # =========================================================================
    # FAMILY 1: list_nat (5 tasks)
    # =========================================================================
    tasks.append(dict(
        task_id="ns_list_nat__01_prefix_last",
        domain="list_nat",
        needs_btree=False,
        fn_name="prefix_last",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def prefix_last(xs: list[int]) -> int:
    running = 0
    prefs = []
    for x in xs:
        running += x
        prefs.append(running)
    if not prefs:
        return 0
    return prefs[-1]
''',
        lean_helpers="",
        fn_def="""def prefix_last (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x) 0""",
        gold_post="f xs = prefix_last xs",
        equiv_post="match xs with | [] => f [] = 0 | h :: t => f (h :: t) = h + prefix_last t",
        equiv_proof="""intro f
  constructor
  · intro h xs
    cases xs with
    | nil =>
      have h0 := h []
      simpa [prefix_last] using h0
    | cons a t =>
      have h1 := h (a :: t)
      have hfold : ∀ (l : List Nat) (init : Nat), l.foldl (fun acc x => acc + x) init = init + l.foldl (fun acc x => acc + x) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons b bs ih => intro init; simp [List.foldl, ih (init + b), ih b, Nat.add_assoc]
      simpa [prefix_last, List.foldl, hfold t a] using h1
  · intro h xs
    cases xs with
    | nil => simpa [prefix_last] using h []
    | cons a t =>
      have hfold : ∀ (l : List Nat) (init : Nat), l.foldl (fun acc x => acc + x) init = init + l.foldl (fun acc x => acc + x) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons b bs ih => intro init; simp [List.foldl, ih (init + b), ih b, Nat.add_assoc]
      simpa [prefix_last, List.foldl, hfold t a] using h (a :: t)""",
        unsound_post="match xs with | [] => f [] = 1 | h :: t => f (h :: t) = h + prefix_last t",
        unsound_x=[[]],
        incomplete_post="match xs with | [] => f [] = 0 | 0 :: t => f (0 :: t) = f (0 :: t) | h :: t => f (h :: t) = h + prefix_last t",
        f_bug_body="match xs with | [] => 0 | 0 :: _ => 9 | h :: t => h + prefix_last t",
        x_diff=[[0, 2]],
    ))

    tasks.append(dict(
        task_id="ns_list_nat__02_dedup_adj_len",
        domain="list_nat",
        needs_btree=False,
        fn_name="dedup_adj_len",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def dedup_adj_len(xs: list[int]) -> int:
    out = []
    for x in xs:
        if not out or out[-1] != x:
            out.append(x)
    return len(out)
''',
        lean_helpers="",
        fn_def="""def dedup_adj_len : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a == b then 0 else 1) + dedup_adj_len (b :: t)""",
        gold_post="f xs = dedup_adj_len xs",
        equiv_post="match xs with | [] => f [] = 0 | [a] => f [a] = 1 | a :: b :: t => (a ≠ b → f (a :: b :: t) = dedup_adj_len (b :: t) + 1) ∧ (a = b → f (a :: b :: t) = dedup_adj_len (b :: t))",
        equiv_proof="""intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [dedup_adj_len] using h []
    | cons a rest =>
      cases rest with
      | nil => simpa [dedup_adj_len] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        constructor <;> intro hc <;> simp [dedup_adj_len, hc, Nat.add_comm] at h1 ⊢ <;> exact h1
  · intro h xs
    cases xs with
    | nil => simpa [dedup_adj_len] using h []
    | cons a rest =>
      cases rest with
      | nil => simpa [dedup_adj_len] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        by_cases hab : a = b
        · simpa [dedup_adj_len, hab] using h1.2 hab
        · simpa [dedup_adj_len, hab, Nat.add_comm] using h1.1 hab""",
        unsound_post="match xs with | [] => f [] = 0 | [a] => f [a] = 1 | a :: b :: t => f (a :: b :: t) = dedup_adj_len (b :: t) + 1",
        unsound_x=[[2, 2]],
        incomplete_post="match xs with | [] => f [] = 0 | [a] => f [a] = 1 | a :: b :: t => (a < b → f (a :: b :: t) = dedup_adj_len (b :: t) + 1) ∧ (a = b → f (a :: b :: t) = dedup_adj_len (b :: t))",
        f_bug_body="match xs with | [] => 0 | [a] => 1 | a :: b :: t => if a > b then 9 else dedup_adj_len (a :: b :: t)",
        x_diff=[[3, 1]],
    ))

    tasks.append(dict(
        task_id="ns_list_nat__03_even_double_sum",
        domain="list_nat",
        needs_btree=False,
        fn_name="even_double_sum",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def even_double_sum(xs: list[int]) -> int:
    total = 0
    for x in xs:
        if x % 2 == 0:
            total += 2 * x
    return total
''',
        lean_helpers="",
        fn_def="""def even_double_sum : List Nat → Nat
  | [] => 0
  | x :: t => (if x % 2 == 0 then 2 * x else 0) + even_double_sum t""",
        gold_post="f xs = even_double_sum xs",
        equiv_post="match xs with | [] => f [] = 0 | x :: t => (x % 2 = 0 → f (x :: t) = x + x + even_double_sum t) ∧ (x % 2 ≠ 0 → f (x :: t) = even_double_sum t)",
        equiv_proof="""intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [even_double_sum] using h []
    | cons x t =>
      have h1 := h (x :: t)
      constructor <;> intro hp <;> simp [even_double_sum, hp] at h1 ⊢ <;> omega
  · intro h xs
    cases xs with
    | nil => simpa [even_double_sum] using h []
    | cons x t =>
      have h1 := h (x :: t)
      by_cases hp : x % 2 = 0
      · have := h1.1 hp; simp [even_double_sum, hp]; omega
      · have := h1.2 hp; simp [even_double_sum, hp]; exact this""",
        unsound_post="match xs with | [] => f [] = 0 | x :: t => (x % 2 = 0 → f (x :: t) = x + even_double_sum t) ∧ (x % 2 ≠ 0 → f (x :: t) = even_double_sum t)",
        unsound_x=[[2]],
        incomplete_post="match xs with | [] => f [] = 0 | x :: t => (x % 2 = 0 → f (x :: t) = x + x + even_double_sum t) ∧ (x % 2 ≠ 0 → x > 1 → f (x :: t) = even_double_sum t)",
        f_bug_body="match xs with | [] => 0 | x :: t => if x == 1 then 9 else even_double_sum (x :: t)",
        x_diff=[[1]],
    ))

    tasks.append(dict(
        task_id="ns_list_nat__04_count_rises",
        domain="list_nat",
        needs_btree=False,
        fn_name="count_rises",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def count_rises(xs: list[int]) -> int:
    cnt = 0
    for i in range(1, len(xs)):
        if xs[i] > xs[i - 1]:
            cnt += 1
    return cnt
''',
        lean_helpers="",
        fn_def="""def count_rises : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a < b then 1 else 0) + count_rises (b :: t)""",
        gold_post="f xs = count_rises xs",
        equiv_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => (b > a → f (a :: b :: t) = count_rises (b :: t) + 1) ∧ (b ≤ a → f (a :: b :: t) = count_rises (b :: t))",
        equiv_proof="""intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [count_rises] using h []
    | cons a r =>
      cases r with
      | nil => simpa [count_rises] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        constructor <;> intro hc <;> simp [count_rises] at h1 ⊢ <;> split at h1 <;> omega
  · intro h xs
    cases xs with
    | nil => simpa [count_rises] using h []
    | cons a r =>
      cases r with
      | nil => simpa [count_rises] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        by_cases hc : a < b
        · have := h1.1 hc; simp [count_rises, hc]; omega
        · have := h1.2 (Nat.le_of_not_lt hc); simp [count_rises, hc]; exact this""",
        unsound_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => (b ≥ a → f (a :: b :: t) = count_rises (b :: t) + 1) ∧ (b < a → f (a :: b :: t) = count_rises (b :: t))",
        unsound_x=[[3, 3]],
        incomplete_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => (b > a → f (a :: b :: t) = count_rises (b :: t) + 1) ∧ (b < a → f (a :: b :: t) = count_rises (b :: t))",
        f_bug_body="match xs with | [] => 0 | [_] => 0 | a :: b :: t => if a == b then 9 else count_rises (a :: b :: t)",
        x_diff=[[2, 2]],
    ))

    tasks.append(dict(
        task_id="ns_list_nat__05_sum_drop_last",
        domain="list_nat",
        needs_btree=False,
        fn_name="sum_drop_last",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def sum_drop_last(xs: list[int]) -> int:
    if len(xs) <= 1:
        return 0
    return sum(xs[:-1])
''',
        lean_helpers="",
        fn_def="""def sum_drop_last : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => a + sum_drop_last (b :: t)""",
        gold_post="f xs = sum_drop_last xs",
        equiv_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => f (a :: b :: t) = sum_drop_last (b :: t) + a",
        equiv_proof="""intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [sum_drop_last] using h []
  | cons a r =>
    cases r with
    | nil => simpa [sum_drop_last] using h [a]
    | cons b t => have h1 := h (a :: b :: t); simp [sum_drop_last, Nat.add_comm] at h1 ⊢; exact h1""",
        unsound_post="match xs with | [] => f [] = 0 | [a] => f [a] = a | a :: b :: t => f (a :: b :: t) = sum_drop_last (b :: t) + a",
        unsound_x=[[4]],
        incomplete_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | 0 :: b :: t => f (0 :: b :: t) = f (0 :: b :: t) | a :: b :: t => f (a :: b :: t) = sum_drop_last (b :: t) + a",
        f_bug_body="match xs with | [] => 0 | [_] => 0 | 0 :: _ :: _ => 9 | a :: b :: t => sum_drop_last (b :: t) + a",
        x_diff=[[0, 2]],
    ))

    # =========================================================================
    # FAMILY 2: list_int (5 tasks)
    # =========================================================================
    tasks.append(dict(
        task_id="ns_list_int__01_clamp_sum",
        domain="list_int",
        needs_btree=False,
        fn_name="clamp_sum",
        args_decl="(xs : List Int)",
        arg_names=["xs"],
        arg_types=["List Int"],
        ret_type="Int",
        pre_body="True",
        py_source='''def clamp_sum(xs: list[int]) -> int:
    total = 0
    for x in xs:
        if x < -5:
            total += -5
        elif x > 5:
            total += 5
        else:
            total += x
    return total
''',
        lean_helpers="",
        fn_def="""def clamp_sum : List Int → Int
  | [] => 0
  | x :: t => (if x < -5 then -5 else if x > 5 then 5 else x) + clamp_sum t""",
        gold_post="f xs = clamp_sum xs",
        equiv_post="match xs with | [] => f [] = 0 | x :: t => f (x :: t) = clamp_sum t + max (-5 : Int) (min (5 : Int) x)",
        equiv_proof="""intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [clamp_sum] using h []
  | cons x t =>
    have h1 := h (x :: t)
    simp [clamp_sum] at h1 ⊢
    omega""",
        unsound_post="match xs with | [] => f [] = 0 | x :: t => f (x :: t) = clamp_sum t + max (-4 : Int) (min (5 : Int) x)",
        unsound_x=[[-5]],
        incomplete_post="match xs with | [] => f [] = 0 | (0 : Int) :: t => f ((0 : Int) :: t) = f ((0 : Int) :: t) | x :: t => f (x :: t) = clamp_sum t + max (-5 : Int) (min (5 : Int) x)",
        f_bug_body="match xs with | [] => 0 | (0 : Int) :: _ => 9 | x :: t => clamp_sum t + max (-5 : Int) (min (5 : Int) x)",
        x_diff=[[0, 2]],
    ))

    tasks.append(dict(
        task_id="ns_list_int__02_delta_sum",
        domain="list_int",
        needs_btree=False,
        fn_name="delta_sum",
        args_decl="(xs : List Int)",
        arg_names=["xs"],
        arg_types=["List Int"],
        ret_type="Int",
        pre_body="True",
        py_source='''def delta_sum(xs: list[int]) -> int:
    total = 0
    for i in range(1, len(xs)):
        total += xs[i] - xs[i - 1]
    return total
''',
        lean_helpers="",
        fn_def="""def delta_sum : List Int → Int
  | [] => 0
  | [_] => 0
  | a :: b :: t => (b - a) + delta_sum (b :: t)""",
        gold_post="f xs = delta_sum xs",
        equiv_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => f (a :: b :: t) = delta_sum (b :: t) + b - a",
        equiv_proof="""intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [delta_sum] using h []
  | cons a r =>
    cases r with
    | nil => simpa [delta_sum] using h [a]
    | cons b t => have h1 := h (a :: b :: t); simp [delta_sum] at h1 ⊢; omega""",
        unsound_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => f (a :: b :: t) = delta_sum (b :: t) + a - b",
        unsound_x=[[1, 4]],
        incomplete_post="match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => b ≠ a → f (a :: b :: t) = delta_sum (b :: t) + b - a",
        f_bug_body="match xs with | [] => 0 | [_] => 0 | a :: b :: t => if a == b then 9 else delta_sum (a :: b :: t)",
        x_diff=[[2, 2]],
    ))

    tasks.append(dict(
        task_id="ns_list_int__03_count_lt_two",
        domain="list_int",
        needs_btree=False,
        fn_name="count_lt_two",
        args_decl="(xs : List Int)",
        arg_names=["xs"],
        arg_types=["List Int"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def count_lt_two(xs: list[int]) -> int:
    c = 0
    for x in xs:
        if x - 2 < 0:
            c += 1
    return c
''',
        lean_helpers="",
        fn_def="""def count_lt_two : List Int → Nat
  | [] => 0
  | x :: t => (if x - 2 < 0 then 1 else 0) + count_lt_two t""",
        gold_post="f xs = count_lt_two xs",
        equiv_post="match xs with | [] => f [] = 0 | x :: t => (x ≤ 1 → f (x :: t) = count_lt_two t + 1) ∧ (x ≥ 2 → f (x :: t) = count_lt_two t)",
        equiv_proof="""intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [count_lt_two] using h []
    | cons x t =>
      have h1 := h (x :: t)
      constructor <;> intro hc <;> simp [count_lt_two] at h1 ⊢ <;> split at h1 <;> omega
  · intro h xs
    cases xs with
    | nil => simpa [count_lt_two] using h []
    | cons x t =>
      have h1 := h (x :: t)
      by_cases hc : x ≤ 1
      · have := h1.1 hc; simp [count_lt_two]; split <;> omega
      · have := h1.2 (by omega); simp [count_lt_two]; split <;> omega""",
        unsound_post="match xs with | [] => f [] = 0 | x :: t => (x ≤ 2 → f (x :: t) = count_lt_two t + 1) ∧ (x ≥ 3 → f (x :: t) = count_lt_two t)",
        unsound_x=[[2]],
        incomplete_post="match xs with | [] => f [] = 0 | x :: t => (x ≤ 0 → f (x :: t) = count_lt_two t + 1) ∧ (x ≥ 2 → f (x :: t) = count_lt_two t)",
        f_bug_body="match xs with | [] => 0 | x :: t => if x == 1 then 9 else count_lt_two (x :: t)",
        x_diff=[[1]],
    ))

    tasks.append(dict(
        task_id="ns_list_int__04_abs_sum",
        domain="list_int",
        needs_btree=False,
        fn_name="abs_sum",
        args_decl="(xs : List Int)",
        arg_names=["xs"],
        arg_types=["List Int"],
        ret_type="Int",
        pre_body="True",
        py_source='''def abs_sum(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += -x if x < 0 else x
    return s
''',
        lean_helpers="",
        fn_def="""def abs_sum : List Int → Int
  | [] => 0
  | x :: t => (if x < 0 then -x else x) + abs_sum t""",
        gold_post="f xs = abs_sum xs",
        equiv_post="match xs with | [] => f [] = 0 | x :: t => f (x :: t) = abs_sum t + max x (-x)",
        equiv_proof="""intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [abs_sum] using h []
  | cons x t => have h1 := h (x :: t); simp [abs_sum] at h1 ⊢; omega""",
        unsound_post="match xs with | [] => f [] = 0 | x :: t => f (x :: t) = abs_sum t + x",
        unsound_x=[[-3]],
        incomplete_post="match xs with | [] => f [] = 0 | (0 : Int) :: t => f ((0 : Int) :: t) = f ((0 : Int) :: t) | x :: t => f (x :: t) = abs_sum t + max x (-x)",
        f_bug_body="match xs with | [] => 0 | (0 : Int) :: _ => 9 | x :: t => abs_sum t + max x (-x)",
        x_diff=[[0, 2]],
    ))

    tasks.append(dict(
        task_id="ns_list_int__05_pos_only_sum",
        domain="list_int",
        needs_btree=False,
        fn_name="pos_only_sum",
        args_decl="(xs : List Int)",
        arg_names=["xs"],
        arg_types=["List Int"],
        ret_type="Int",
        pre_body="True",
        py_source='''def pos_only_sum(xs: list[int]) -> int:
    total = 0
    for x in xs:
        if x > 0:
            total += x
    return total
''',
        lean_helpers="",
        fn_def="""def pos_only_sum : List Int → Int
  | [] => 0
  | x :: t => (if x > 0 then x else 0) + pos_only_sum t""",
        gold_post="f xs = pos_only_sum xs",
        equiv_post="match xs with | [] => f [] = 0 | x :: t => f (x :: t) = pos_only_sum t + max (0 : Int) x",
        equiv_proof="""intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [pos_only_sum] using h []
  | cons x t => have h1 := h (x :: t); simp [pos_only_sum] at h1 ⊢; omega""",
        unsound_post="match xs with | [] => f [] = 0 | x :: t => f (x :: t) = pos_only_sum t + max (1 : Int) x",
        unsound_x=[[-2]],
        incomplete_post="match xs with | [] => f [] = 0 | x :: t => x ≤ 0 → f (x :: t) = pos_only_sum t + max (0 : Int) x",
        f_bug_body="match xs with | [] => 0 | x :: t => if x ≤ 0 then pos_only_sum t + max (0 : Int) x else 0",
        x_diff=[[4]],
    ))

    # =========================================================================
    # FAMILY 3: option_nat (5 tasks)
    # =========================================================================
    tasks.append(dict(
        task_id="ns_option_nat__01_safe_head_add",
        domain="option_nat",
        needs_btree=False,
        fn_name="safe_head_add",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Option Nat",
        pre_body="True",
        py_source='''def safe_head_add(xs: list[int]):
    if not xs:
        return None
    return xs[0] + 3
''',
        lean_helpers="",
        fn_def="""def safe_head_add : List Nat → Option Nat
  | [] => none
  | h :: _ => some (h + 3)""",
        gold_post="f xs = safe_head_add xs",
        equiv_post="match xs with | [] => f [] = none | h :: t => f (h :: t) = some (3 + h)",
        equiv_proof="""intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [safe_head_add] using h []
  | cons a t => have h1 := h (a :: t); simpa [safe_head_add, Nat.add_comm] using h1""",
        unsound_post="match xs with | [] => f [] = some 3 | h :: t => f (h :: t) = some (3 + h)",
        unsound_x=[[]],
        incomplete_post="match xs with | [] => f [] = none | 0 :: t => f (0 :: t) = f (0 :: t) | h :: t => f (h :: t) = some (3 + h)",
        f_bug_body="match xs with | [] => none | 0 :: _ => none | h :: _ => some (3 + h)",
        x_diff=[[0]],
    ))

    tasks.append(dict(
        task_id="ns_option_nat__02_find_first_gt",
        domain="option_nat",
        needs_btree=False,
        fn_name="find_first_gt",
        args_decl="(xs : List Nat) (k : Nat)",
        arg_names=["xs", "k"],
        arg_types=["List Nat", "Nat"],
        ret_type="Option Nat",
        pre_body="True",
        py_source='''def find_first_gt(xs: list[int], k: int):
    for x in xs:
        if x > k:
            return x
    return None
''',
        lean_helpers="",
        fn_def="""def find_first_gt : List Nat → Nat → Option Nat
  | [], _ => none
  | h :: t, k => if h > k then some h else find_first_gt t k""",
        gold_post="f xs k = find_first_gt xs k",
        equiv_post="match xs with | [] => f [] k = none | h :: t => (k < h → f (h :: t) k = some h) ∧ (h ≤ k → f (h :: t) k = find_first_gt t k)",
        equiv_proof="""intro f
  constructor
  · intro h xs k
    cases xs with
    | nil => simpa [find_first_gt] using h [] k
    | cons a t =>
      have h1 := h (a :: t) k
      constructor <;> intro hc <;> simp [find_first_gt] at h1 ⊢
      · rw [if_pos hc] at h1; exact h1
      · rw [if_neg (Nat.not_lt.mpr hc)] at h1; exact h1
  · intro h xs k
    cases xs with
    | nil => simpa [find_first_gt] using h [] k
    | cons a t =>
      have h1 := h (a :: t) k
      by_cases hc : k < a
      · simpa [find_first_gt, hc] using h1.1 hc
      · simpa [find_first_gt, hc] using h1.2 (Nat.le_of_not_lt hc)""",
        unsound_post="match xs with | [] => f [] k = none | h :: t => (k ≤ h → f (h :: t) k = some h) ∧ (h < k → f (h :: t) k = find_first_gt t k)",
        unsound_x=[[3], 3],
        incomplete_post="match xs with | [] => f [] k = none | h :: t => (k < h → f (h :: t) k = some h) ∧ (h < k → f (h :: t) k = find_first_gt t k)",
        f_bug_body="match xs with | [] => none | h :: t => if h == k then some 9 else find_first_gt (h :: t) k",
        x_diff=[[2], 2],
    ))

    tasks.append(dict(
        task_id="ns_option_nat__03_safe_sub_chain",
        domain="option_nat",
        needs_btree=False,
        fn_name="safe_sub_chain",
        args_decl="(a b c : Nat)",
        arg_names=["a", "b", "c"],
        arg_types=["Nat", "Nat", "Nat"],
        ret_type="Option Nat",
        pre_body="True",
        py_source='''def safe_sub_chain(a: int, b: int, c: int):
    if a < b:
        return None
    r = a - b
    if r < c:
        return None
    return r - c
''',
        lean_helpers="",
        fn_def="""def safe_sub_chain (a b c : Nat) : Option Nat :=
  if a < b then none else if a - b < c then none else some (a - b - c)""",
        gold_post="f a b c = safe_sub_chain a b c",
        equiv_post="(b + c ≤ a → f a b c = some (a - (b + c))) ∧ (a < b + c → f a b c = none)",
        equiv_proof="""intro f
  constructor
  · intro h a b c
    have h1 := h a b c
    constructor <;> intro hc <;> simp [safe_sub_chain] at h1 ⊢
    · have h1a : ¬ a < b := by omega
      have h1b : ¬ a - b < c := by omega
      rw [if_neg h1a, if_neg h1b] at h1
      rw [h1]; congr 1; omega
    · by_cases hab : a < b
      · rw [if_pos hab] at h1; exact h1
      · have hbc : a - b < c := by omega
        rw [if_neg hab, if_pos hbc] at h1; exact h1
  · intro h a b c
    have h1 := h a b c
    by_cases hc : b + c ≤ a
    · have h1a : ¬ a < b := by omega
      have h1b : ¬ a - b < c := by omega
      simp [safe_sub_chain, h1a, h1b, h1.1 hc]; omega
    · have hlt : a < b + c := by omega
      have hn := h1.2 hlt
      by_cases hab : a < b
      · simp [safe_sub_chain, hab, hn]
      · have hbc : a - b < c := by omega
        simp [safe_sub_chain, hab, hbc, hn]""",
        unsound_post="(b + c < a → f a b c = some (a - (b + c))) ∧ (a ≤ b + c → f a b c = none)",
        unsound_x=[5, 2, 3],
        incomplete_post="(b + c + 1 ≤ a → f a b c = some (a - (b + c))) ∧ (a < b + c → f a b c = none)",
        f_bug_body="if a == b + c then none else safe_sub_chain a b c",
        x_diff=[5, 2, 3],
    ))

    tasks.append(dict(
        task_id="ns_option_nat__04_safe_div_mod",
        domain="option_nat",
        needs_btree=False,
        fn_name="safe_div_mod",
        args_decl="(a b : Nat)",
        arg_names=["a", "b"],
        arg_types=["Nat", "Nat"],
        ret_type="Option Nat",
        pre_body="True",
        py_source='''def safe_div_mod(a: int, b: int):
    if b == 0:
        return None
    return (a // b) + (a % b)
''',
        lean_helpers="",
        fn_def="""def safe_div_mod (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b + a % b)""",
        gold_post="f a b = safe_div_mod a b",
        equiv_post="(b = 0 → f a b = none) ∧ (b > 0 → f a b = some (a % b + a / b))",
        equiv_proof="""intro f
  constructor
  · intro h a b
    have h1 := h a b
    constructor <;> intro hb
    · simpa [safe_div_mod, hb] using h1
    · have hne : (b == 0) = false := by simp; omega
      simpa [safe_div_mod, hne, Nat.add_comm] using h1
  · intro h a b
    have h1 := h a b
    by_cases hb : b = 0
    · simpa [safe_div_mod, hb] using h1.1 hb
    · have hgt : b > 0 := Nat.pos_of_ne_zero hb
      have hne : (b == 0) = false := by simp [hb]
      simpa [safe_div_mod, hne, Nat.add_comm] using h1.2 hgt""",
        unsound_post="(b = 0 → f a b = some 0) ∧ (b > 0 → f a b = some (a % b + a / b))",
        unsound_x=[7, 0],
        incomplete_post="(b = 0 → f a b = none) ∧ (b > 1 → f a b = some (a % b + a / b))",
        f_bug_body="if b == 1 then none else safe_div_mod a b",
        x_diff=[7, 1],
    ))

    tasks.append(dict(
        task_id="ns_option_nat__05_opt_max_or",
        domain="option_nat",
        needs_btree=False,
        fn_name="opt_max_or",
        args_decl="(o1 o2 : Option Nat)",
        arg_names=["o1", "o2"],
        arg_types=["Option Nat", "Option Nat"],
        ret_type="Option Nat",
        pre_body="True",
        py_source='''def opt_max_or(o1, o2):
    if o1 is None:
        return o2
    if o2 is None:
        return o1
    return o1 if o1 >= o2 else o2
''',
        lean_helpers="",
        fn_def="""def opt_max_or (o1 o2 : Option Nat) : Option Nat :=
  match o1, o2 with
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≥ b then a else b)""",
        gold_post="f o1 o2 = opt_max_or o1 o2",
        equiv_post="match o1, o2 with | none, y => f none y = y | some a, none => f (some a) none = some a | some a, some b => f (some a) (some b) = some (max b a)",
        equiv_proof="""intro f
  constructor <;> intro h o1 o2 <;> cases o1 <;> cases o2
  · simpa [opt_max_or] using h none none
  · simpa [opt_max_or] using h none (some _)
  · simpa [opt_max_or] using h (some _) none
  · rename_i a b; have h1 := h (some a) (some b); by_cases hab : a ≥ b <;> simp [opt_max_or, hab] at h1 ⊢ <;> rw [h1] <;> congr 1 <;> omega
  · simpa [opt_max_or] using h none none
  · simpa [opt_max_or] using h none (some _)
  · simpa [opt_max_or] using h (some _) none
  · rename_i a b; have h1 := h (some a) (some b); by_cases hab : a ≥ b <;> simp [opt_max_or, hab] at h1 ⊢ <;> rw [h1] <;> congr 1 <;> omega""",
        unsound_post="match o1, o2 with | none, y => f none y = none | some a, none => f (some a) none = some a | some a, some b => f (some a) (some b) = some (max b a)",
        unsound_x=[None, 4],
        incomplete_post="match o1, o2 with | none, y => f none y = y | some a, none => f (some a) none = some a | some a, some b => a ≥ b → f (some a) (some b) = some (max b a)",
        f_bug_body="match o1, o2 with | none, y => y | some a, none => some a | some a, some b => if a ≥ b then some a else none",
        x_diff=[2, 5],
    ))

    # =========================================================================
    # FAMILY 4: prod_state (5 tasks)
    # =========================================================================
    tasks.append(dict(
        task_id="ns_prod_state__01_bounded_step",
        domain="prod_state",
        needs_btree=False,
        fn_name="bounded_step",
        args_decl="(p : Nat × Nat)",
        arg_names=["p"],
        arg_types=["Nat × Nat"],
        ret_type="Nat × Nat",
        pre_body="True",
        py_source='''def bounded_step(p: tuple[int, int]) -> tuple[int, int]:
    a, b = p
    na = a + 2
    if na > 10:
        return (10, b + 1)
    return (na, b)
''',
        lean_helpers="",
        fn_def="""def bounded_step (p : Nat × Nat) : Nat × Nat :=
  let na := p.1 + 2
  if na > 10 then (10, p.2 + 1) else (na, p.2)""",
        gold_post="f p = bounded_step p",
        equiv_post="(f p).1 = min 10 (p.1 + 2) ∧ (p.1 ≥ 9 → (f p).2 = p.2 + 1) ∧ (p.1 ≤ 8 → (f p).2 = p.2)",
        equiv_proof="""intro f
  constructor
  · intro h p
    have h1 := h p
    rcases p with ⟨a, b⟩
    by_cases hc : a + 2 > 10
    · simp [bounded_step, hc] at h1; rw [h1]; refine ⟨by omega, fun _ => rfl, fun hle => by omega⟩
    · simp [bounded_step, hc] at h1; rw [h1]; refine ⟨by omega, fun hge => by omega, fun _ => rfl⟩
  · intro h p
    have ⟨h1, h2, h3⟩ := h p
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · by_cases hc : a + 2 > 10 <;> simp [bounded_step, hc] at h1 ⊢ <;> omega
    · by_cases hc : a + 2 > 10
      · have := h2 (by omega); simp [bounded_step, hc]; exact this
      · have := h3 (by omega); simp [bounded_step, hc]; exact this""",
        unsound_post="(f p).1 = min 10 (p.1 + 2) ∧ (p.1 ≥ 8 → (f p).2 = p.2 + 1) ∧ (p.1 ≤ 7 → (f p).2 = p.2)",
        unsound_x=[(8, 0)],
        incomplete_post="(f p).1 = min 10 (p.1 + 2) ∧ (p.1 ≥ 10 → (f p).2 = p.2 + 1) ∧ (p.1 ≤ 8 → (f p).2 = p.2)",
        f_bug_body="if p.1 == 9 then (10, p.2) else bounded_step p",
        x_diff=[(9, 0)],
    ))

    tasks.append(dict(
        task_id="ns_prod_state__02_interval_norm",
        domain="prod_state",
        needs_btree=False,
        fn_name="interval_norm",
        args_decl="(p : Nat × Nat)",
        arg_names=["p"],
        arg_types=["Nat × Nat"],
        ret_type="Nat × Nat",
        pre_body="True",
        py_source='''def interval_norm(p: tuple[int, int]) -> tuple[int, int]:
    lo, hi = p
    if lo <= hi:
        return (lo, hi)
    return (hi, lo)
''',
        lean_helpers="",
        fn_def="""def interval_norm (p : Nat × Nat) : Nat × Nat :=
  if p.1 ≤ p.2 then (p.1, p.2) else (p.2, p.1)""",
        gold_post="f p = interval_norm p",
        equiv_post="(f p).1 = min p.1 p.2 ∧ (f p).2 = max p.1 p.2",
        equiv_proof="""intro f
  constructor
  · intro h p
    have h1 := h p; rcases p with ⟨a, b⟩
    by_cases hc : a ≤ b <;> simp [interval_norm, hc] at h1 <;> rw [h1] <;> constructor <;> omega
  · intro h p
    have ⟨h1, h2⟩ := h p; rcases p with ⟨a, b⟩
    apply Prod.ext <;> (by_cases hc : a ≤ b <;> simp [interval_norm, hc] at h1 h2 ⊢ <;> omega)""",
        unsound_post="(f p).1 = min p.1 p.2 ∧ (f p).2 = max p.1 p.2 + 1",
        unsound_x=[(2, 5)],
        incomplete_post="(f p).1 = min p.1 p.2 ∧ (p.1 ≤ p.2 → (f p).2 = max p.1 p.2)",
        f_bug_body="if p.1 ≤ p.2 then (p.1, p.2) else (p.2, 0)",
        x_diff=[(5, 2)],
    ))

    tasks.append(dict(
        task_id="ns_prod_state__03_swap_add",
        domain="prod_state",
        needs_btree=False,
        fn_name="swap_add",
        args_decl="(p : Nat × Nat)",
        arg_names=["p"],
        arg_types=["Nat × Nat"],
        ret_type="Nat × Nat",
        pre_body="True",
        py_source='''def swap_add(p: tuple[int, int]) -> tuple[int, int]:
    a, b = p
    if a > b:
        return (b, a + 1)
    return (a, b + 1)
''',
        lean_helpers="",
        fn_def="""def swap_add (p : Nat × Nat) : Nat × Nat :=
  if p.1 > p.2 then (p.2, p.1 + 1) else (p.1, p.2 + 1)""",
        gold_post="f p = swap_add p",
        equiv_post="(f p).1 = min p.2 p.1 ∧ (f p).2 = max p.2 p.1 + 1",
        equiv_proof="""intro f
  constructor
  · intro h p
    have h1 := h p; rcases p with ⟨a, b⟩
    by_cases hc : a > b <;> simp [swap_add, hc] at h1 <;> rw [h1] <;> constructor <;> omega
  · intro h p
    have ⟨h1, h2⟩ := h p; rcases p with ⟨a, b⟩
    apply Prod.ext <;> (by_cases hc : a > b <;> simp [swap_add, hc] at h1 h2 ⊢ <;> omega)""",
        unsound_post="(f p).1 = min p.2 p.1 ∧ (f p).2 = max p.2 p.1",
        unsound_x=[(3, 1)],
        incomplete_post="(f p).1 = min p.2 p.1 ∧ (p.1 ≤ p.2 → (f p).2 = max p.2 p.1 + 1)",
        f_bug_body="if p.1 ≤ p.2 then (p.1, p.2 + 1) else (p.2, 0)",
        x_diff=[(5, 2)],
    ))

    tasks.append(dict(
        task_id="ns_prod_state__04_count_parity_pair",
        domain="prod_state",
        needs_btree=False,
        fn_name="count_parity_pair",
        args_decl="(xs : List Nat)",
        arg_names=["xs"],
        arg_types=["List Nat"],
        ret_type="Nat × Nat",
        pre_body="True",
        py_source='''def count_parity_pair(xs: list[int]) -> tuple[int, int]:
    ev = 0
    od = 0
    for x in xs:
        if x % 2 == 0:
            ev += 1
        else:
            od += 1
    return (ev, od)
''',
        lean_helpers="",
        fn_def="""def count_parity_pair : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: t =>
    let r := count_parity_pair t
    if x % 2 == 0 then (r.1 + 1, r.2) else (r.1, r.2 + 1)""",
        gold_post="f xs = count_parity_pair xs",
        equiv_post="match xs with | [] => f [] = (0, 0) | x :: t => (x % 2 = 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2)) ∧ (x % 2 ≠ 0 → f (x :: t) = ((count_parity_pair t).1, (count_parity_pair t).2 + 1))",
        equiv_proof="""intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [count_parity_pair] using h []
    | cons x t =>
      have h1 := h (x :: t)
      constructor <;> intro hp <;> simpa [count_parity_pair, hp] using h1
  · intro h xs
    cases xs with
    | nil => simpa [count_parity_pair] using h []
    | cons x t =>
      have h1 := h (x :: t)
      by_cases hp : x % 2 = 0
      · simpa [count_parity_pair, hp] using h1.1 hp
      · simpa [count_parity_pair, hp] using h1.2 hp""",
        unsound_post="match xs with | [] => f [] = (0, 0) | x :: t => (x % 2 = 0 → f (x :: t) = ((count_parity_pair t).1, (count_parity_pair t).2 + 1)) ∧ (x % 2 ≠ 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2))",
        unsound_x=[[2]],
        incomplete_post="match xs with | [] => f [] = (0, 0) | x :: t => (x % 2 = 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2)) ∧ (x = 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2))",
        f_bug_body="match xs with | [] => (0, 0) | x :: t => if x % 2 == 0 then ((count_parity_pair t).1 + 1, (count_parity_pair t).2) else (0, 0)",
        x_diff=[[1]],
    ))

    tasks.append(dict(
        task_id="ns_prod_state__05_stack_step",
        domain="prod_state",
        needs_btree=False,
        fn_name="stack_step",
        args_decl="(st : Nat × Nat) (push : Bool) (v : Nat)",
        arg_names=["st", "push", "v"],
        arg_types=["Nat × Nat", "Bool", "Nat"],
        ret_type="Nat × Nat",
        pre_body="True",
        py_source='''def stack_step(st: tuple[int, int], push: bool, v: int) -> tuple[int, int]:
    top, sz = st
    if push:
        return (v, sz + 1)
    if sz == 0:
        return (0, 0)
    return (top, sz - 1)
''',
        lean_helpers="",
        fn_def="""def stack_step (st : Nat × Nat) (push : Bool) (v : Nat) : Nat × Nat :=
  if push then (v, st.2 + 1) else if st.2 == 0 then (0, 0) else (st.1, st.2 - 1)""",
        gold_post="f st push v = stack_step st push v",
        equiv_post="(push = true → f st push v = (v, st.2 + 1)) ∧ (push = false → st.2 = 0 → f st push v = (0, 0)) ∧ (push = false → st.2 > 0 → f st push v = (st.1, st.2 - 1))",
        equiv_proof="""intro f
  constructor
  · intro h st push v
    have h1 := h st push v
    refine ⟨fun hp => by simpa [stack_step, hp] using h1, fun hp h0 => by simpa [stack_step, hp, h0] using h1, fun hp hgt => ?_⟩
    have hne : (st.2 == 0) = false := by simp; omega
    simpa [stack_step, hp, hne] using h1
  · intro h st push v
    have ⟨h1, h2, h3⟩ := h st push v
    cases push
    · by_cases h0 : st.2 = 0
      · simpa [stack_step, h0] using h2 rfl h0
      · have hgt : st.2 > 0 := Nat.pos_of_ne_zero h0
        have hne : (st.2 == 0) = false := by simp [h0]
        simpa [stack_step, hne] using h3 rfl hgt
    · simpa [stack_step] using h1 rfl""",
        unsound_post="(push = true → f st push v = (v, st.2 + 1)) ∧ (push = false → st.2 = 0 → f st push v = (st.1, 0)) ∧ (push = false → st.2 > 0 → f st push v = (st.1, st.2 - 1))",
        unsound_x=[(5, 0), False, 1],
        incomplete_post="(push = true → f st push v = (v, st.2 + 1)) ∧ (push = false → st.2 = 0 → f st push v = (0, 0)) ∧ (push = false → st.2 > 1 → f st push v = (st.1, st.2 - 1))",
        f_bug_body="if !push && st.2 == 1 then (9, 0) else stack_step st push v",
        x_diff=[(5, 1), False, 1],
    ))

    # =========================================================================
    # FAMILY 5: btree_alg (5 tasks)
    # =========================================================================
    tasks.append(dict(
        task_id="ns_btree_alg__01_mirror_size",
        domain="btree_alg",
        needs_btree=True,
        fn_name="mirror_size",
        args_decl="(t : BTree)",
        arg_names=["t"],
        arg_types=["BTree"],
        ret_type="Nat",
        pre_body="True",
        py_source=BTREE_PY_PRELUDE + '''
def mirror_size(t) -> int:
    return btree_size(btree_mirror(t))
''',
        lean_helpers="""def btree_size : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => 1 + btree_size l + btree_size r

def btree_mirror : BTree → BTree
  | BTree.leaf v => BTree.leaf v
  | BTree.node l r => BTree.node (btree_mirror r) (btree_mirror l)""",
        fn_def="""def mirror_size (t : BTree) : Nat :=
  btree_size (btree_mirror t)""",
        gold_post="f t = mirror_size t",
        equiv_post="match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = btree_size l + btree_size r + 1",
        equiv_proof="""have hms : ∀ t : BTree, btree_size (btree_mirror t) = btree_size t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [btree_mirror, btree_size, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [mirror_size, btree_mirror, btree_size] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [mirror_size, hms, btree_size] at h1 ⊢; omega""",
        unsound_post="match t with | BTree.leaf v => f (BTree.leaf v) = 0 | BTree.node l r => f (BTree.node l r) = btree_size l + btree_size r + 1",
        unsound_x=[("leaf", 2)],
        incomplete_post="match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => btree_size l = btree_size r → f (BTree.node l r) = btree_size l + btree_size r + 1",
        f_bug_body="match t with | BTree.leaf _ => 1 | BTree.node l r => if btree_size l == btree_size r then btree_size l + btree_size r + 1 else 0",
        x_diff=[("node", ("node", ("leaf", 1), ("leaf", 2)), ("leaf", 3))],
    ))

    tasks.append(dict(
        task_id="ns_btree_alg__02_leaf_sum_inc",
        domain="btree_alg",
        needs_btree=True,
        fn_name="leaf_sum_inc",
        args_decl="(t : BTree)",
        arg_names=["t"],
        arg_types=["BTree"],
        ret_type="Nat",
        pre_body="True",
        py_source=BTREE_PY_PRELUDE + '''
def leaf_sum_inc(t) -> int:
    if t[0] == "leaf":
        return t[1] + 1
    return leaf_sum_inc(t[1]) + leaf_sum_inc(t[2])
''',
        lean_helpers="""def btree_leaf_sum : BTree → Nat
  | BTree.leaf v => v
  | BTree.node l r => btree_leaf_sum l + btree_leaf_sum r

def btree_leaf_count : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => btree_leaf_count l + btree_leaf_count r""",
        fn_def="""def leaf_sum_inc : BTree → Nat
  | BTree.leaf v => v + 1
  | BTree.node l r => leaf_sum_inc l + leaf_sum_inc r""",
        gold_post="f t = leaf_sum_inc t",
        equiv_post="f t = btree_leaf_sum t + btree_leaf_count t",
        equiv_proof="""have hls : ∀ t : BTree, leaf_sum_inc t = btree_leaf_sum t + btree_leaf_count t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [leaf_sum_inc, btree_leaf_sum, btree_leaf_count, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> simpa [hls] using h t""",
        unsound_post="f t = btree_leaf_sum t + 1",
        unsound_x=[("node", ("leaf", 1), ("leaf", 2))],
        incomplete_post="match t with | BTree.leaf v => v > 0 → f (BTree.leaf v) = btree_leaf_sum (BTree.leaf v) + btree_leaf_count (BTree.leaf v) | BTree.node l r => f (BTree.node l r) = btree_leaf_sum (BTree.node l r) + btree_leaf_count (BTree.node l r)",
        f_bug_body="match t with | BTree.leaf 0 => 9 | _ => btree_leaf_sum t + btree_leaf_count t",
        x_diff=[("leaf", 0)],
    ))

    tasks.append(dict(
        task_id="ns_btree_alg__03_depth_mirror",
        domain="btree_alg",
        needs_btree=True,
        fn_name="depth_mirror",
        args_decl="(t : BTree)",
        arg_names=["t"],
        arg_types=["BTree"],
        ret_type="Nat",
        pre_body="True",
        py_source=BTREE_PY_PRELUDE + '''
def depth_mirror(t) -> int:
    return btree_depth(btree_mirror(t))
''',
        lean_helpers="""def btree_depth : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => 1 + max (btree_depth l) (btree_depth r)

def btree_mirror : BTree → BTree
  | BTree.leaf v => BTree.leaf v
  | BTree.node l r => BTree.node (btree_mirror r) (btree_mirror l)""",
        fn_def="""def depth_mirror (t : BTree) : Nat :=
  btree_depth (btree_mirror t)""",
        gold_post="f t = depth_mirror t",
        equiv_post="match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = max (btree_depth l) (btree_depth r) + 1",
        equiv_proof="""have hdm : ∀ t : BTree, btree_depth (btree_mirror t) = btree_depth t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [btree_mirror, btree_depth, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [depth_mirror, btree_mirror, btree_depth] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [depth_mirror, hdm, btree_depth] at h1 ⊢; omega""",
        unsound_post="match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = min (btree_depth l) (btree_depth r) + 1",
        unsound_x=[("node", ("node", ("leaf", 1), ("leaf", 2)), ("leaf", 3))],
        incomplete_post="match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => btree_depth l = btree_depth r → f (BTree.node l r) = max (btree_depth l) (btree_depth r) + 1",
        f_bug_body="match t with | BTree.leaf _ => 1 | BTree.node l r => if btree_depth l == btree_depth r then max (btree_depth l) (btree_depth r) + 1 else 0",
        x_diff=[("node", ("node", ("leaf", 1), ("leaf", 2)), ("leaf", 3))],
    ))

    tasks.append(dict(
        task_id="ns_btree_alg__04_leaf_count_double",
        domain="btree_alg",
        needs_btree=True,
        fn_name="leaf_count_double",
        args_decl="(t : BTree)",
        arg_names=["t"],
        arg_types=["BTree"],
        ret_type="Nat",
        pre_body="True",
        py_source=BTREE_PY_PRELUDE + '''
def leaf_count_double(t) -> int:
    return 2 * btree_leaf_count(t)
''',
        lean_helpers="""def btree_leaf_count : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => btree_leaf_count l + btree_leaf_count r""",
        fn_def="""def leaf_count_double (t : BTree) : Nat :=
  2 * btree_leaf_count t""",
        gold_post="f t = leaf_count_double t",
        equiv_post="match t with | BTree.leaf v => f (BTree.leaf v) = 2 | BTree.node l r => f (BTree.node l r) = leaf_count_double l + leaf_count_double r",
        equiv_proof="""intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [leaf_count_double, btree_leaf_count] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [leaf_count_double, btree_leaf_count] at h1 ⊢; omega""",
        unsound_post="match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = leaf_count_double l + leaf_count_double r",
        unsound_x=[("leaf", 0)],
        incomplete_post="match t with | BTree.leaf v => f (BTree.leaf v) = 2 | BTree.node l r => leaf_count_double l = leaf_count_double r → f (BTree.node l r) = leaf_count_double l + leaf_count_double r",
        f_bug_body="match t with | BTree.leaf _ => 2 | BTree.node l r => if leaf_count_double l == leaf_count_double r then leaf_count_double l + leaf_count_double r else 0",
        x_diff=[("node", ("node", ("leaf", 1), ("leaf", 2)), ("leaf", 3))],
    ))

    tasks.append(dict(
        task_id="ns_btree_alg__05_max_leaf_mirror",
        domain="btree_alg",
        needs_btree=True,
        fn_name="max_leaf_mirror",
        args_decl="(t : BTree)",
        arg_names=["t"],
        arg_types=["BTree"],
        ret_type="Nat",
        pre_body="True",
        py_source=BTREE_PY_PRELUDE + '''
def max_leaf_mirror(t) -> int:
    return btree_max_leaf(btree_mirror(t))
''',
        lean_helpers="""def btree_max_leaf : BTree → Nat
  | BTree.leaf v => v
  | BTree.node l r => max (btree_max_leaf l) (btree_max_leaf r)

def btree_mirror : BTree → BTree
  | BTree.leaf v => BTree.leaf v
  | BTree.node l r => BTree.node (btree_mirror r) (btree_mirror l)""",
        fn_def="""def max_leaf_mirror (t : BTree) : Nat :=
  btree_max_leaf (btree_mirror t)""",
        gold_post="f t = max_leaf_mirror t",
        equiv_post="match t with | BTree.leaf v => f (BTree.leaf v) = v | BTree.node l r => f (BTree.node l r) = max (btree_max_leaf l) (btree_max_leaf r)",
        equiv_proof="""have hmm : ∀ t : BTree, btree_max_leaf (btree_mirror t) = btree_max_leaf t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [btree_mirror, btree_max_leaf, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [max_leaf_mirror, btree_mirror, btree_max_leaf] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [max_leaf_mirror, hmm, btree_max_leaf] at h1 ⊢; exact h1""",
        unsound_post="match t with | BTree.leaf v => f (BTree.leaf v) = v | BTree.node l r => f (BTree.node l r) = btree_max_leaf l",
        unsound_x=[("node", ("leaf", 1), ("leaf", 5))],
        incomplete_post="match t with | BTree.leaf v => f (BTree.leaf v) = v | BTree.node l r => btree_max_leaf l ≥ btree_max_leaf r → f (BTree.node l r) = max (btree_max_leaf l) (btree_max_leaf r)",
        f_bug_body="match t with | BTree.leaf v => v | BTree.node l _ => btree_max_leaf l",
        x_diff=[("node", ("leaf", 1), ("leaf", 5))],
    ))

    # =========================================================================
    # FAMILY 6: list_pair (5 tasks)
    # =========================================================================
    tasks.append(dict(
        task_id="ns_list_pair__01_pair_sum_total",
        domain="list_pair",
        needs_btree=False,
        fn_name="pair_sum_total",
        args_decl="(ps : List (Nat × Nat))",
        arg_names=["ps"],
        arg_types=["List (Nat × Nat)"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def pair_sum_total(ps: list[tuple[int, int]]) -> int:
    total = 0
    for a, b in ps:
        total += a + b
    return total
''',
        lean_helpers="",
        fn_def="""def pair_sum_total : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: t => (a + b) + pair_sum_total t""",
        gold_post="f ps = pair_sum_total ps",
        equiv_post="match ps with | [] => f [] = 0 | (a, b) :: t => f ((a, b) :: t) = pair_sum_total t + b + a",
        equiv_proof="""intro f
  constructor <;> intro h ps <;> cases ps with
  | nil => simpa [pair_sum_total] using h []
  | cons ab t => rcases ab with ⟨a, b⟩; have h1 := h ((a, b) :: t); simp [pair_sum_total] at h1 ⊢; omega""",
        unsound_post="match ps with | [] => f [] = 0 | (a, b) :: t => f ((a, b) :: t) = pair_sum_total t + a",
        unsound_x=[[(1, 3)]],
        incomplete_post="match ps with | [] => f [] = 0 | (0, b) :: t => f ((0, b) :: t) = f ((0, b) :: t) | (a, b) :: t => f ((a, b) :: t) = pair_sum_total t + b + a",
        f_bug_body="match ps with | [] => 0 | (0, _) :: _ => 9 | (a, b) :: t => pair_sum_total t + b + a",
        x_diff=[[(0, 2)]],
    ))

    tasks.append(dict(
        task_id="ns_list_pair__02_rle_total_len",
        domain="list_pair",
        needs_btree=False,
        fn_name="rle_total_len",
        args_decl="(ps : List (Nat × Nat))",
        arg_names=["ps"],
        arg_types=["List (Nat × Nat)"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def rle_total_len(ps: list[tuple[int, int]]) -> int:
    n = 0
    for _val, cnt in ps:
        n += cnt
    return n
''',
        lean_helpers="",
        fn_def="""def rle_total_len : List (Nat × Nat) → Nat
  | [] => 0
  | (_, c) :: t => c + rle_total_len t""",
        gold_post="f ps = rle_total_len ps",
        equiv_post="match ps with | [] => f [] = 0 | p :: t => f (p :: t) = rle_total_len t + p.2",
        equiv_proof="""intro f
  constructor <;> intro h ps <;> cases ps with
  | nil => simpa [rle_total_len] using h []
  | cons ab t => rcases ab with ⟨a, b⟩; have h1 := h ((a, b) :: t); simp [rle_total_len] at h1 ⊢; omega""",
        unsound_post="match ps with | [] => f [] = 0 | p :: t => f (p :: t) = rle_total_len t + p.1",
        unsound_x=[[(7, 2)]],
        incomplete_post="match ps with | [] => f [] = 0 | (a, 0) :: t => f ((a, 0) :: t) = f ((a, 0) :: t) | p :: t => f (p :: t) = rle_total_len t + p.2",
        f_bug_body="match ps with | [] => 0 | (_, 0) :: _ => 9 | p :: t => rle_total_len t + p.2",
        x_diff=[[(1, 0)]],
    ))

    tasks.append(dict(
        task_id="ns_list_pair__03_lookup_first",
        domain="list_pair",
        needs_btree=False,
        fn_name="lookup_first",
        args_decl="(ps : List (Nat × Nat)) (k : Nat)",
        arg_names=["ps", "k"],
        arg_types=["List (Nat × Nat)", "Nat"],
        ret_type="Option Nat",
        pre_body="True",
        py_source='''def lookup_first(ps: list[tuple[int, int]], k: int):
    for key, val in ps:
        if key == k:
            return val
    return None
''',
        lean_helpers="",
        fn_def="""def lookup_first : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (key, val) :: t, k => if key == k then some val else lookup_first t k""",
        gold_post="f ps k = lookup_first ps k",
        equiv_post="match ps with | [] => f [] k = none | (key, val) :: t => (key = k → f ((key, val) :: t) k = some val) ∧ (key ≠ k → f ((key, val) :: t) k = lookup_first t k)",
        equiv_proof="""intro f
  constructor
  · intro h ps k
    cases ps with
    | nil => simpa [lookup_first] using h [] k
    | cons kv t =>
      rcases kv with ⟨key, val⟩
      have h1 := h ((key, val) :: t) k
      constructor <;> intro hc <;> simpa [lookup_first, hc] using h1
  · intro h ps k
    cases ps with
    | nil => simpa [lookup_first] using h [] k
    | cons kv t =>
      rcases kv with ⟨key, val⟩
      have h1 := h ((key, val) :: t) k
      by_cases hc : key = k
      · simpa [lookup_first, hc] using h1.1 hc
      · simpa [lookup_first, hc] using h1.2 hc""",
        unsound_post="match ps with | [] => f [] k = none | (key, val) :: t => (key = k → f ((key, val) :: t) k = some key) ∧ (key ≠ k → f ((key, val) :: t) k = lookup_first t k)",
        unsound_x=[[(2, 9)], 2],
        incomplete_post="match ps with | [] => f [] k = none | (key, val) :: t => (key = k → f ((key, val) :: t) k = some val) ∧ (key > k → f ((key, val) :: t) k = lookup_first t k)",
        f_bug_body="match ps with | [] => none | (key, val) :: t => if key < k then some 9 else lookup_first ((key, val) :: t) k",
        x_diff=[[(1, 5)], 2],
    ))

    tasks.append(dict(
        task_id="ns_list_pair__04_count_valid_iv",
        domain="list_pair",
        needs_btree=False,
        fn_name="count_valid_iv",
        args_decl="(ps : List (Nat × Nat))",
        arg_names=["ps"],
        arg_types=["List (Nat × Nat)"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def count_valid_iv(ps: list[tuple[int, int]]) -> int:
    c = 0
    for lo, hi in ps:
        if lo <= hi:
            c += 1
    return c
''',
        lean_helpers="",
        fn_def="""def count_valid_iv : List (Nat × Nat) → Nat
  | [] => 0
  | (lo, hi) :: t => (if lo ≤ hi then 1 else 0) + count_valid_iv t""",
        gold_post="f ps = count_valid_iv ps",
        equiv_post="match ps with | [] => f [] = 0 | (lo, hi) :: t => (hi ≥ lo → f ((lo, hi) :: t) = count_valid_iv t + 1) ∧ (hi < lo → f ((lo, hi) :: t) = count_valid_iv t)",
        equiv_proof="""intro f
  constructor
  · intro h ps
    cases ps with
    | nil => simpa [count_valid_iv] using h []
    | cons lh t =>
      rcases lh with ⟨lo, hi⟩
      have h1 := h ((lo, hi) :: t)
      constructor <;> intro hc <;> simp [count_valid_iv] at h1 ⊢ <;> split at h1 <;> omega
  · intro h ps
    cases ps with
    | nil => simpa [count_valid_iv] using h []
    | cons lh t =>
      rcases lh with ⟨lo, hi⟩
      have h1 := h ((lo, hi) :: t)
      by_cases hc : lo ≤ hi
      · have := h1.1 hc; simp [count_valid_iv, hc]; omega
      · have := h1.2 (Nat.lt_of_not_ge hc); simp [count_valid_iv, hc]; exact this""",
        unsound_post="match ps with | [] => f [] = 0 | (lo, hi) :: t => (hi > lo → f ((lo, hi) :: t) = count_valid_iv t + 1) ∧ (hi ≤ lo → f ((lo, hi) :: t) = count_valid_iv t)",
        unsound_x=[[(3, 3)]],
        incomplete_post="match ps with | [] => f [] = 0 | (lo, hi) :: t => (hi > lo → f ((lo, hi) :: t) = count_valid_iv t + 1) ∧ (hi < lo → f ((lo, hi) :: t) = count_valid_iv t)",
        f_bug_body="match ps with | [] => 0 | (lo, hi) :: t => if lo == hi then 9 else count_valid_iv ((lo, hi) :: t)",
        x_diff=[[(3, 3)]],
    ))

    tasks.append(dict(
        task_id="ns_list_pair__05_max_width",
        domain="list_pair",
        needs_btree=False,
        fn_name="max_width",
        args_decl="(ps : List (Nat × Nat))",
        arg_names=["ps"],
        arg_types=["List (Nat × Nat)"],
        ret_type="Nat",
        pre_body="True",
        py_source='''def max_width(ps: list[tuple[int, int]]) -> int:
    best = 0
    for lo, hi in ps:
        w = hi - lo if hi >= lo else 0
        if w > best:
            best = w
    return best
''',
        lean_helpers="",
        fn_def="""def max_width : List (Nat × Nat) → Nat
  | [] => 0
  | (lo, hi) :: t => max (hi - lo) (max_width t)""",
        gold_post="f ps = max_width ps",
        equiv_post="match ps with | [] => f [] = 0 | (lo, hi) :: t => f ((lo, hi) :: t) = max (max_width t) (hi - lo)",
        equiv_proof="""intro f
  constructor <;> intro h ps <;> cases ps with
  | nil => simpa [max_width] using h []
  | cons lh t => rcases lh with ⟨lo, hi⟩; have h1 := h ((lo, hi) :: t); simp [max_width] at h1 ⊢; omega""",
        unsound_post="match ps with | [] => f [] = 0 | (lo, hi) :: t => f ((lo, hi) :: t) = max (max_width t) (lo - hi)",
        unsound_x=[[(1, 5)]],
        incomplete_post="match ps with | [] => f [] = 0 | (0, hi) :: t => f ((0, hi) :: t) = f ((0, hi) :: t) | (lo, hi) :: t => f ((lo, hi) :: t) = max (max_width t) (hi - lo)",
        f_bug_body="match ps with | [] => 0 | (0, _) :: _ => 9 | (lo, hi) :: t => max (max_width t) (hi - lo)",
        x_diff=[[(0, 4)]],
    ))

    assert len(tasks) == 30, f"Expected 30 tasks, got {len(tasks)}"
    return tasks


def fn_type_str(t: dict) -> str:
    return " → ".join(t["arg_types"] + [t["ret_type"]])


def make_lean_proof_file(t: dict) -> str:
    fn = t["fn_name"]
    fty = fn_type_str(t)
    args_decl = t["args_decl"]
    args_sp = " ".join(t["arg_names"])
    prelude = (BTREE_PRELUDE + "\n") if t["needs_btree"] else ""
    helpers = (t["lean_helpers"] + "\n\n") if t["lean_helpers"] else ""

    ux_lits = " ".join(py_val_to_lean(v, ty) for v, ty in zip(t["unsound_x"], t["arg_types"]))
    dx_lits = " ".join(py_val_to_lean(v, ty) for v, ty in zip(t["x_diff"], t["arg_types"]))
    ux_pat = ", ".join(py_val_to_lean(v, ty) for v, ty in zip(t["unsound_x"], t["arg_types"]))
    dx_pat = ", ".join(py_val_to_lean(v, ty) for v, ty in zip(t["x_diff"], t["arg_types"]))

    return f"""-- Auto-generated Exp 85 Lean 4.22.0 bank verification for {t['task_id']}
{prelude}{helpers}{t['fn_def']}

def Pre {args_decl} : Prop := {t['pre_body']}
def Post_gold (f : {fty}) {args_decl} : Prop := {t['gold_post']}
def Post_equiv (f : {fty}) {args_decl} : Prop := {t['equiv_post']}
def Post_unsound (f : {fty}) {args_decl} : Prop := {t['unsound_post']}
def Post_incomplete (f : {fty}) {args_decl} : Prop := {t['incomplete_post']}

theorem exp85_gold_sound : ∀ {args_decl}, Pre {args_sp} → Post_gold {fn} {args_sp} := by
  intro {args_sp} _
  rfl

theorem exp85_gold_unique : ∀ (f : {fty}), (∀ {args_decl}, Pre {args_sp} → Post_gold f {args_sp}) → (∀ {args_decl}, Pre {args_sp} → f {args_sp} = {fn} {args_sp}) := by
  intro f h {args_sp} hp
  exact h {args_sp} hp

theorem exp85_equiv_iff : ∀ (f : {fty}), (∀ {args_decl}, Pre {args_sp} → Post_gold f {args_sp}) ↔ (∀ {args_decl}, Pre {args_sp} → Post_equiv f {args_sp}) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  {t['equiv_proof']}

theorem exp85_unsound_witness : ∃ {args_decl}, Pre {args_sp} ∧ ¬ Post_unsound {fn} {args_sp} := by
  refine ⟨{ux_pat}, trivial, ?_⟩
  simp only [Post_unsound, {fn}]
  decide

def f_bug_oracle {args_decl} : {t['ret_type']} := {t['f_bug_body']}

theorem exp85_incomplete_admits_bug : ∀ {args_decl}, Pre {args_sp} → Post_incomplete f_bug_oracle {args_sp} := by
  intro {args_sp} _
  simp only [Post_incomplete, f_bug_oracle, {fn}]
  try cases {t['arg_names'][0]}
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [{fn}])
  all_goals (try (constructor <;> simp_all [{fn}] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ {args_decl}, Pre {args_sp} ∧ f_bug_oracle {args_sp} ≠ {fn} {args_sp} := by
  refine ⟨{dx_pat}, trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ {args_decl}, Pre {args_sp} → Post_equiv {fn} {args_sp} := by
  exact (exp85_equiv_iff {fn}).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
"""


def verify_task_lean_and_diff(t: dict, idx: int) -> dict:
    # 1. Write source.py and run differential oracle (>= 110 inputs)
    SRC_DIR.mkdir(parents=True, exist_ok=True)
    sp = SRC_DIR / f"{t['task_id']}.py"
    sp.write_text(t["py_source"])
    ns: dict = {}
    exec(compile(t["py_source"], str(sp), "exec"), ns)
    py_fn = ns[t["fn_name"]]

    test_inputs = gen_test_inputs(t["arg_types"], seed=2026122585 + idx, n=110)
    prelude = (BTREE_PRELUDE + "\n") if t["needs_btree"] else ""
    helpers = (t["lean_helpers"] + "\n\n") if t["lean_helpers"] else ""
    eval_lines = [prelude, helpers, t["fn_def"], ""]
    for inp in test_inputs:
        lits = " ".join(py_val_to_lean(v, ty) for v, ty in zip(inp, t["arg_types"]))
        eval_lines.append(f"#eval {t['fn_name']} {lits}")
    with tempfile.TemporaryDirectory(prefix="exp85_diff_") as td:
        ef = Path(td) / "diff.lean"
        ef.write_text("\n".join(eval_lines) + "\n")
        r = subprocess.run(["lean", str(ef)], capture_output=True, text=True, timeout=45)
        if r.returncode != 0:
            raise RuntimeError(f"Diff lean failed on {t['task_id']}: {r.stderr[:400]}")
        out_lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
        assert len(out_lines) == len(test_inputs), f"{t['task_id']}: expected {len(test_inputs)} evals, got {len(out_lines)}"
        n_div = 0
        for inp, oln in zip(test_inputs, out_lines):
            lv = parse_lean_eval(oln, t["ret_type"])
            pv = py_fn(*inp)
            if lv != pv:
                n_div += 1
        assert n_div == 0, f"{t['task_id']}: {n_div} Python-Lean divergences!"

    # 2. Verify 7 Lean 4.22.0 theorems
    PROOFS_DIR.mkdir(parents=True, exist_ok=True)
    pf = PROOFS_DIR / f"{t['task_id']}.lean"
    pf.write_text(make_lean_proof_file(t))
    r2 = subprocess.run(["lean", str(pf)], capture_output=True, text=True, timeout=60)
    if r2.returncode != 0:
        raise RuntimeError(f"Proof failed on {t['task_id']}:\n{r2.stdout}\n{r2.stderr}")
    axioms_used = set()
    for ln in r2.stdout.splitlines():
        if "depends on axioms:" in ln:
            m = re.search(r"\[([^\]]*)\]", ln)
            if m:
                for ax in m.group(1).split(","):
                    ax = ax.strip()
                    if ax:
                        axioms_used.add(ax)
    bad_ax = axioms_used - ALLOWED_AXIOMS
    assert not bad_ax, f"{t['task_id']}: forbidden axioms {bad_ax}"
    return dict(task_id=t["task_id"], n_diff=len(test_inputs), n_div=0, n_theorems=7, axioms=sorted(axioms_used))


def extract_18_gold_free_features(it: dict) -> list[float]:
    s = it["cand_spec"]
    fn_s = it["fn_def"]
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_']*|\d+|[≤≥≠<>:=+\-\*∧∨→]", s)
    fn_toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", fn_s))
    s_toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", s))
    jacc = len(fn_toks & s_toks) / max(1, len(fn_toks | s_toks))
    return [
        float(len(s)),
        float(len(toks)),
        float(s.count("match ")),
        float(s.count("| ")),
        float(s.count("∧")),
        float(s.count("→")),
        float(s.count(" = ")),
        float(s.count(" ≤ ") + s.count(" ≥ ") + s.count(" < ") + s.count(" > ")),
        float(s.count("+")),
        float(s.count("-")),
        float(s.count("if ")),
        float(s.count("max ") + s.count("min ")),
        float(s.count("none") + s.count("some")),
        float(s.count("isSome")),
        float(s.count(".1") + s.count(".2")),
        float(len(re.findall(r"\b\d+\b", s))),
        float(s.count(it["fn_name"])),
        float(jacc),
    ]


def run_cue_gate(bank: list[dict]) -> dict:
    X = np.array([extract_18_gold_free_features(it) for it in bank], dtype=float)
    y = np.array([it["y"] for it in bank], dtype=int)
    tids = [it["task_id"] for it in bank]
    uniq_tids = sorted(set(tids))
    out = {}
    for name, clf in [
        ("outer_loto_gold_free_18f_logreg", make_pipeline(StandardScaler(), LogisticRegression(max_iter=1000, random_state=2026122585))),
        ("outer_loto_gold_free_18f_rf", RandomForestClassifier(n_estimators=200, max_depth=3, random_state=2026122585)),
    ]:
        preds = np.zeros(len(bank))
        for tid in uniq_tids:
            te = np.array([t == tid for t in tids])
            tr = ~te
            clf.fit(X[tr], y[tr])
            preds[te] = clf.predict_proba(X[te])[:, 1]
        rps = float(np.mean((preds - y) ** 2))
        auroc = float(roc_auc_score(y, preds))
        out[name] = dict(rps=rps, auroc=auroc)
    const_rps = float(np.mean((np.mean(y) - y) ** 2))
    out["const_rps"] = const_rps
    out["gate_pass"] = bool(
        out["outer_loto_gold_free_18f_logreg"]["auroc"] <= 0.65
        and out["outer_loto_gold_free_18f_rf"]["auroc"] <= 0.65
        and out["outer_loto_gold_free_18f_logreg"]["rps"] >= 0.19
        and out["outer_loto_gold_free_18f_rf"]["rps"] >= 0.19
    )
    return out


def main():
    RES.mkdir(parents=True, exist_ok=True)
    tasks = make_specs()
    print(f"Verifying {len(tasks)} non-scalar tasks (Lean 4.22.0 + Python diff oracle)...", flush=True)
    receipts = []
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        futs = {ex.submit(verify_task_lean_and_diff, t, i): t["task_id"] for i, t in enumerate(tasks)}
        for f in cf.as_completed(futs):
            receipts.append(f.result())
    receipts.sort(key=lambda r: r["task_id"])
    total_diff = sum(r["n_diff"] for r in receipts)
    total_thms = sum(r["n_theorems"] for r in receipts)
    print(f"VERIFIED: {len(receipts)}/30 tasks, {total_thms}/210 Lean proofs, {total_diff} Python-Lean diff checks (0 divergences)!", flush=True)

    bank = []
    for t in tasks:
        fty = fn_type_str(t)
        base = dict(
            task_id=t["task_id"],
            domain=t["domain"],
            needs_btree=t["needs_btree"],
            fn_name=t["fn_name"],
            args_decl=t["args_decl"],
            arg_names=t["arg_names"],
            arg_types=t["arg_types"],
            ret_type=t["ret_type"],
            fn_type=fty,
            pre_body=t["pre_body"],
            python_source=t["py_source"],
            lean_helpers=t["lean_helpers"],
            fn_def=t["fn_def"],
            f_bug_params=" ".join(t["arg_names"]),
            gold_spec=f"def Post_prop (f : {fty}) {t['args_decl']} : Prop := {t['gold_post']}",
            unsound_x_oracle=t["unsound_x"],
            f_bug_oracle=t["f_bug_body"],
            x_diff_oracle=t["x_diff"],
        )
        for variant, y, post_expr in [
            ("equiv_rewrite", 1, t["equiv_post"]),
            ("unsound_spec", 0, t["unsound_post"]),
            ("wrong_prog_incomplete", 0, t["incomplete_post"]),
        ]:
            it = dict(base)
            it["id"] = f"{t['task_id']}__{variant}"
            it["variant"] = variant
            it["y"] = y
            it["cand_post"] = post_expr
            it["cand_spec"] = f"def Post_prop (f : {fty}) {t['args_decl']} : Prop := {post_expr}"
            bank.append(it)

    (RES / "bank85.json").write_text(json.dumps(bank, indent=2) + "\n")
    (RES / "bank85_lean_receipts.json").write_text(json.dumps(receipts, indent=2) + "\n")

    cue = run_cue_gate(bank)
    (RES / "cue_gate85.json").write_text(json.dumps(cue, indent=2) + "\n")
    print("CUE GATE 85:", json.dumps(cue, indent=2))


if __name__ == "__main__":
    main()
