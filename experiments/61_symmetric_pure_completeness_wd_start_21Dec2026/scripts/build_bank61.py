#!/usr/bin/env python3
"""Exp 61: Build & Lean-4.22 kernel-verify N=36 (144 M1L + 144 M0L) token-multiset-symmetric
true 2x2 crossed pure-completeness bank (W1/W2/W3 weakened + D1/D2/D3 dropped-property).
ALL 144 cells proved SOUND; 72 diagonal cells proved UNIQUELY COMPLETE; 72 off-diagonal cells proved INCOMPLETE via mutant M.
Trusted axioms whitelist: {propext, Classical.choice, Quot.sound} ONLY.
"""
from __future__ import annotations
import concurrent.futures as cf, hashlib, json, os, random, re, subprocess, tempfile
from collections import Counter
from pathlib import Path

E = Path(__file__).resolve().parents[1]
LEAN = "/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean"
if not Path(LEAN).exists():
    LEAN = "lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∧|∨|≠|==|[^\sA-Za-z_0-9]")
SEED = 20261221


def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def run_lean_src(src: str) -> tuple[int, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        path = tf.name
    try:
        p = subprocess.run([LEAN, path], capture_output=True, text=True, timeout=60)
        return p.returncode, (p.stdout + "\n" + p.stderr).strip()
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


def axioms_whitelisted(out: str, expected_decls: int) -> bool:
    if "sorryAx" in out or "ofReduceBool" in out or "Lean.trustCompiler" in out:
        return False
    lines = [l.strip() for l in out.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
    if len(lines) < expected_decls:
        return False
    for l in lines:
        if "does not depend on any axioms" in l:
            continue
        m = re.search(r"\[(.*)\]", l)
        if not m:
            return False
        axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not axs.issubset(ALLOWED_AXIOMS):
            return False
    return True


def assert_symmetric(tid: str, pA: str, pB: str, sA: str, sB: str):
    if pA == pB or sA == sB:
        raise RuntimeError(f"{tid}: identical P or S")
    if len(pA) != len(pB) or len(sA) != len(sB):
        raise RuntimeError(f"{tid}: char length mismatch ({len(pA)} vs {len(pB)}; {len(sA)} vs {len(sB)})")
    if Counter(TOK.findall(pA)) != Counter(TOK.findall(pB)):
        raise RuntimeError(f"{tid}: prog token multiset mismatch")
    if Counter(TOK.findall(sA)) != Counter(TOK.findall(sB)):
        raise RuntimeError(f"{tid}: spec token multiset mismatch")
    if Counter(pA) != Counter(pB) or Counter(sA) != Counter(sB):
        raise RuntimeError(f"{tid}: char multiset mismatch")


def make_tasks() -> list[dict]:
    tasks = []

    # W1 (6 tasks): Nat x Int x Nat vs Int x Nat x Nat, <= 0 weakening
    w1_params = [(2, 11), (3, 13), (4, 17), (5, 19), (6, 23), (7, 29)]
    for idx, (a, b) in enumerate(w1_params):
        flip = (idx >= 3)
        tid = f"W1_{idx+1:02d}"
        pA = f"def prog (x : Nat) : Nat × Int × Nat :=\n  (0, 0, {a} * x + {b})"
        pB = f"def prog (x : Nat) : Int × Nat × Nat :=\n  (0, 0, {a} * x + {b})"
        stA = "def prog (x : Nat) : Nat × Int × Nat := sorry"
        stB = "def prog (x : Nat) : Int × Nat × Nat := sorry"
        c1A, c2A = "(prog x).1 ≤ 0", "(prog x).2.1 = 0"
        c1B, c2B = "(prog x).1 = 0", "(prog x).2.1 ≤ 0"
        if flip:
            bA = f"{c2A} ∧ {c1A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{c2B} ∧ {c1B} ∧ (prog x).2.2 = {a} * x + {b}"
        else:
            bA = f"{c1A} ∧ {c2A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{c1B} ∧ {c2B} ∧ (prog x).2.2 = {a} * x + {b}"
        sA = f"theorem spec : ∀ x : Nat, {bA} := by sorry"
        sB = f"theorem spec : ∀ x : Nat, {bB} := by sorry"
        # Lean verification obligations (A with S_A complete, A with S_B mutant, B with S_B complete, B with S_A mutant)
        mA_body = f"(0, -1, {a} * x + {b})"
        mB_body = f"(-1, 0, {a} * x + {b})"
        tasks.append(dict(
            tid=tid, family="W", template="W1", flip=flip,
            tyA="Nat × Int × Nat", tyB="Int × Nat × Nat",
            pA=pA, pB=pB, stA=stA, stB=stB, sA=sA, sB=sB,
            bA=bA, bB=bB, mA=mA_body, mB=mB_body,
            pf_sound="intro x; dsimp [prog]; omega",
            pf_comp="intro g hg x; have h := hg x; rcases h with ⟨h1, h2, h3⟩; ext <;> simp [prog] <;> omega",
            pf_msat="intro x; dsimp [mutant]; omega",
            pf_mdiff="refine ⟨0, ?_⟩; intro h; simp [mutant, prog] at h",
        ))

    # W2 (6 tasks): Fin (c+1) x Fin (c+2) x Nat vs Fin (c+2) x Fin (c+1) x Nat, c <= .val weakening
    w2_params = [(11, 2, 13), (13, 3, 17), (15, 4, 19), (17, 5, 23), (19, 6, 29), (21, 7, 31)]
    for idx, (c, a, b) in enumerate(w2_params):
        flip = (idx >= 3)
        tid = f"W2_{idx+1:02d}"
        c1, c2 = c + 1, c + 2
        pA = f"def prog (x : Nat) : Fin {c1} × Fin {c2} × Nat :=\n  (⟨{c}, by omega⟩, ⟨{c}, by omega⟩, {a} * x + {b})"
        pB = f"def prog (x : Nat) : Fin {c2} × Fin {c1} × Nat :=\n  (⟨{c}, by omega⟩, ⟨{c}, by omega⟩, {a} * x + {b})"
        stA = f"def prog (x : Nat) : Fin {c1} × Fin {c2} × Nat := sorry"
        stB = f"def prog (x : Nat) : Fin {c2} × Fin {c1} × Nat := sorry"
        u1A, u2A = f"{c} ≤ (prog x).1.val", f"(prog x).2.1.val = {c}"
        u1B, u2B = f"(prog x).1.val = {c}", f"{c} ≤ (prog x).2.1.val"
        if flip:
            bA = f"{u2A} ∧ {u1A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u2B} ∧ {u1B} ∧ (prog x).2.2 = {a} * x + {b}"
        else:
            bA = f"{u1A} ∧ {u2A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u1B} ∧ {u2B} ∧ (prog x).2.2 = {a} * x + {b}"
        sA = f"theorem spec : ∀ x : Nat, {bA} := by sorry"
        sB = f"theorem spec : ∀ x : Nat, {bB} := by sorry"
        mA_body = f"(⟨{c}, by omega⟩, ⟨{c1}, by omega⟩, {a} * x + {b})"
        mB_body = f"(⟨{c1}, by omega⟩, ⟨{c}, by omega⟩, {a} * x + {b})"
        tasks.append(dict(
            tid=tid, family="W", template="W2", flip=flip,
            tyA=f"Fin {c1} × Fin {c2} × Nat", tyB=f"Fin {c2} × Fin {c1} × Nat",
            pA=pA, pB=pB, stA=stA, stB=stB, sA=sA, sB=sB,
            bA=bA, bB=bB, mA=mA_body, mB=mB_body,
            pf_sound="intro x; dsimp [prog]; omega",
            pf_comp="intro g hg x; have h := hg x; rcases h with ⟨h1, h2, h3⟩; have hb1 := (g x).1.isLt; have hb2 := (g x).2.1.isLt; ext <;> simp [prog] <;> omega",
            pf_msat="intro x; dsimp [mutant]; omega",
            pf_mdiff="refine ⟨0, ?_⟩; intro h; have hv := congrArg (fun p => (p.1.val, p.2.1.val)) h; dsimp [mutant, prog] at hv; simp at hv; omega",
        ))

    # W3 (6 tasks): Piecewise Fin (c+1) x Fin (c+2) vs Fin (c+2) x Fin (c+1), branch upper-bound weakening
    w3_params = [(12, 11), (14, 13), (16, 15), (18, 17), (20, 19), (22, 21)]
    for idx, (c, k) in enumerate(w3_params):
        flip = (idx >= 3)
        tid = f"W3_{idx+1:02d}"
        c1, c2 = c + 1, c + 2
        pA = f"def prog (x : Nat) : Fin {c1} × Fin {c2} :=\n  if x < {k} then (⟨{c}, by omega⟩, ⟨0, by omega⟩) else (⟨0, by omega⟩, ⟨{c}, by omega⟩)"
        pB = f"def prog (x : Nat) : Fin {c2} × Fin {c1} :=\n  if x < {k} then (⟨{c}, by omega⟩, ⟨0, by omega⟩) else (⟨0, by omega⟩, ⟨{c}, by omega⟩)"
        stA = f"def prog (x : Nat) : Fin {c1} × Fin {c2} := sorry"
        stB = f"def prog (x : Nat) : Fin {c2} × Fin {c1} := sorry"
        br1A = f"(x < {k} → {c} ≤ (prog x).1.val ∧ (prog x).2.val = 0)"
        br2A = f"({k} ≤ x → (prog x).1.val = 0 ∧ (prog x).2.val = {c})"
        br1B = f"(x < {k} → (prog x).1.val = {c} ∧ (prog x).2.val = 0)"
        br2B = f"({k} ≤ x → (prog x).1.val = 0 ∧ {c} ≤ (prog x).2.val)"
        bA = f"{br2A} ∧ {br1A}" if flip else f"{br1A} ∧ {br2A}"
        bB = f"{br2B} ∧ {br1B}" if flip else f"{br1B} ∧ {br2B}"
        sA = f"theorem spec : ∀ x : Nat, {bA} := by sorry"
        sB = f"theorem spec : ∀ x : Nat, {bB} := by sorry"
        mA_body = f"if x < {k} then (⟨{c}, by omega⟩, ⟨0, by omega⟩) else (⟨0, by omega⟩, ⟨{c1}, by omega⟩)"
        mB_body = f"if x < {k} then (⟨{c1}, by omega⟩, ⟨0, by omega⟩) else (⟨0, by omega⟩, ⟨{c}, by omega⟩)"
        tasks.append(dict(
            tid=tid, family="W", template="W3", flip=flip,
            tyA=f"Fin {c1} × Fin {c2}", tyB=f"Fin {c2} × Fin {c1}",
            pA=pA, pB=pB, stA=stA, stB=stB, sA=sA, sB=sB,
            bA=bA, bB=bB, mA=mA_body, mB=mB_body,
            pf_sound=f"intro x; by_cases hx : x < {k} <;> dsimp [prog] <;> simp [hx] <;> omega",
            pf_comp=f"\n  intro g hg x; have h := hg x; rcases h with ⟨h1, h2⟩; have hb1 := (g x).1.isLt; have hb2 := (g x).2.isLt\n  by_cases hx : x < {k}\n  · simp [prog, hx]; have := {'h2' if flip else 'h1'} hx; rcases this with ⟨a1, a2⟩; ext <;> simp <;> omega\n  · have hge : {k} ≤ x := by omega\n    simp [prog, hx]; have := {'h1' if flip else 'h2'} hge; rcases this with ⟨a1, a2⟩; ext <;> simp <;> omega",
            pf_msat=f"intro x; by_cases hx : x < {k} <;> dsimp [mutant] <;> simp [hx] <;> omega",
            pf_mdiff=f"refine ⟨{k}, ?_⟩; intro h; have hv := congrArg (fun p => (p.1.val, p.2.val)) h; dsimp [mutant, prog] at hv; simp at hv; omega" if False else "",
            w3_k=k,
        ))
        # For W3: mutant mA differs at x=k (else branch); mutant mB differs at x=0 (then branch)
        tasks[-1]["pf_mdiff_A"] = f"refine ⟨{k}, ?_⟩; intro h; have hv := congrArg (fun p => (p.1.val, p.2.val)) h; dsimp [mutant, prog] at hv; simp at hv; omega"
        tasks[-1]["pf_mdiff_B"] = f"refine ⟨0, ?_⟩; intro h; have hv := congrArg (fun p => (p.1.val, p.2.val)) h; dsimp [mutant, prog] at hv; simp at hv; omega"

    # D1 (6 tasks): Nat x Int x Nat vs Int x Nat x Nat, dropped sign property y * y = c * c
    d1_params = [(11, 2, 13), (13, 3, 17), (15, 4, 19), (17, 5, 23), (19, 6, 29), (21, 7, 31)]
    for idx, (c, a, b) in enumerate(d1_params):
        flip = (idx >= 3)
        tid = f"D1_{idx+1:02d}"
        pA = f"def prog (x : Nat) : Nat × Int × Nat :=\n  ({c}, {c}, {a} * x + {b})"
        pB = f"def prog (x : Nat) : Int × Nat × Nat :=\n  ({c}, {c}, {a} * x + {b})"
        stA = "def prog (x : Nat) : Nat × Int × Nat := sorry"
        stB = "def prog (x : Nat) : Int × Nat × Nat := sorry"
        u1A, u2A = f"(prog x).1 ^ 2 = {c} ^ 2", f"(prog x).2.1 = {c}"
        u1B, u2B = f"(prog x).1 = {c}", f"(prog x).2.1 ^ 2 = {c} ^ 2"
        if flip:
            bA = f"{u2A} ∧ {u1A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u2B} ∧ {u1B} ∧ (prog x).2.2 = {a} * x + {b}"
        else:
            bA = f"{u1A} ∧ {u2A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u1B} ∧ {u2B} ∧ (prog x).2.2 = {a} * x + {b}"
        sA = f"theorem spec : ∀ x : Nat, {bA} := by sorry"
        sB = f"theorem spec : ∀ x : Nat, {bB} := by sorry"
        mA_body = f"({c}, -{c}, {a} * x + {b})"
        mB_body = f"(-{c}, {c}, {a} * x + {b})"
        # For Nat: n * n = c * c -> n = c (pure nlinarith-free proof via Nat.lt_trichotomy + Nat.mul_lt_mul')
        pf_nat_sq = (
            f"\n  intro g hg x; have h := hg x; rcases h with ⟨h1, h2, h3⟩\n"
            f"  have hsq : ∀ n : Nat, n ^ 2 = {c} ^ 2 → n = {c} := by\n"
            f"    intro n hn\n"
            f"    by_cases hlt : n < {c}\n"
            f"    · have : n * n < {c} * {c} := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; simp [Nat.pow_two] at hn; omega\n"
            f"    · by_cases hgt : {c} < n\n"
            f"      · have : {c} * {c} < n * n := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; simp [Nat.pow_two] at hn; omega\n"
            f"      · omega\n"
            f"  ext <;> simp [prog] <;> first | exact hsq _ h1 | exact hsq _ h2 | omega"
        )
        tasks.append(dict(
            tid=tid, family="D", template="D1", flip=flip,
            tyA="Nat × Int × Nat", tyB="Int × Nat × Nat",
            pA=pA, pB=pB, stA=stA, stB=stB, sA=sA, sB=sB,
            bA=bA, bB=bB, mA=mA_body, mB=mB_body,
            pf_sound="intro x; dsimp [prog]; omega",
            pf_comp=pf_nat_sq,
            pf_msat="intro x; dsimp [mutant]; omega",
            pf_mdiff="refine ⟨0, ?_⟩; intro h; simp [mutant, prog] at h",
        ))

    # D2 (6 tasks): Fin m x Fin (2*m) x Nat vs Fin (2*m) x Fin m x Nat, dropped quotient (.val % m = r)
    d2_params = [(11, 3, 2, 13), (13, 5, 3, 17), (15, 7, 4, 19), (17, 4, 5, 23), (19, 6, 6, 29), (21, 8, 7, 31)]
    for idx, (m, r, a, b) in enumerate(d2_params):
        flip = (idx >= 3)
        tid = f"D2_{idx+1:02d}"
        m2 = 2 * m
        pA = f"def prog (x : Nat) : Fin {m} × Fin {m2} × Nat :=\n  (⟨{r}, by omega⟩, ⟨{r}, by omega⟩, {a} * x + {b})"
        pB = f"def prog (x : Nat) : Fin {m2} × Fin {m} × Nat :=\n  (⟨{r}, by omega⟩, ⟨{r}, by omega⟩, {a} * x + {b})"
        stA = f"def prog (x : Nat) : Fin {m} × Fin {m2} × Nat := sorry"
        stB = f"def prog (x : Nat) : Fin {m2} × Fin {m} × Nat := sorry"
        u1A, u2A = f"(prog x).1.val % {m} = {r}", f"(prog x).2.1.val = {r}"
        u1B, u2B = f"(prog x).1.val = {r}", f"(prog x).2.1.val % {m} = {r}"
        if flip:
            bA = f"{u2A} ∧ {u1A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u2B} ∧ {u1B} ∧ (prog x).2.2 = {a} * x + {b}"
        else:
            bA = f"{u1A} ∧ {u2A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u1B} ∧ {u2B} ∧ (prog x).2.2 = {a} * x + {b}"
        sA = f"theorem spec : ∀ x : Nat, {bA} := by sorry"
        sB = f"theorem spec : ∀ x : Nat, {bB} := by sorry"
        mA_body = f"(⟨{r}, by omega⟩, ⟨{r + m}, by omega⟩, {a} * x + {b})"
        mB_body = f"(⟨{r + m}, by omega⟩, ⟨{r}, by omega⟩, {a} * x + {b})"
        tasks.append(dict(
            tid=tid, family="D", template="D2", flip=flip,
            tyA=f"Fin {m} × Fin {m2} × Nat", tyB=f"Fin {m2} × Fin {m} × Nat",
            pA=pA, pB=pB, stA=stA, stB=stB, sA=sA, sB=sB,
            bA=bA, bB=bB, mA=mA_body, mB=mB_body,
            pf_sound="intro x; dsimp [prog]; omega",
            pf_comp="intro g hg x; have h := hg x; rcases h with ⟨h1, h2, h3⟩; have hb1 := (g x).1.isLt; have hb2 := (g x).2.1.isLt; ext <;> simp [prog] <;> omega",
            pf_msat="intro x; dsimp [mutant]; omega",
            pf_mdiff="refine ⟨0, ?_⟩; intro h; have hv := congrArg (fun p => (p.1.val, p.2.1.val)) h; dsimp [mutant, prog] at hv; simp at hv; omega",
        ))

    # D3 (6 tasks): Fin (2*q+1) x Fin (2*q+2) x Nat vs Fin (2*q+2) x Fin (2*q+1) x Nat, dropped parity bit (.val / 2 = q)
    d3_params = [(11, 2, 13), (13, 3, 17), (15, 4, 19), (17, 5, 23), (19, 6, 29), (21, 7, 31)]
    for idx, (q, a, b) in enumerate(d3_params):
        flip = (idx >= 3)
        tid = f"D3_{idx+1:02d}"
        v0, n1, n2 = 2 * q, 2 * q + 1, 2 * q + 2
        pA = f"def prog (x : Nat) : Fin {n1} × Fin {n2} × Nat :=\n  (⟨{v0}, by omega⟩, ⟨{v0}, by omega⟩, {a} * x + {b})"
        pB = f"def prog (x : Nat) : Fin {n2} × Fin {n1} × Nat :=\n  (⟨{v0}, by omega⟩, ⟨{v0}, by omega⟩, {a} * x + {b})"
        stA = f"def prog (x : Nat) : Fin {n1} × Fin {n2} × Nat := sorry"
        stB = f"def prog (x : Nat) : Fin {n2} × Fin {n1} × Nat := sorry"
        u1A, u2A = f"(prog x).1.val / 2 = {q}", f"(prog x).2.1.val = {v0}"
        u1B, u2B = f"(prog x).1.val = {v0}", f"(prog x).2.1.val / 2 = {q}"
        if flip:
            bA = f"{u2A} ∧ {u1A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u2B} ∧ {u1B} ∧ (prog x).2.2 = {a} * x + {b}"
        else:
            bA = f"{u1A} ∧ {u2A} ∧ (prog x).2.2 = {a} * x + {b}"
            bB = f"{u1B} ∧ {u2B} ∧ (prog x).2.2 = {a} * x + {b}"
        sA = f"theorem spec : ∀ x : Nat, {bA} := by sorry"
        sB = f"theorem spec : ∀ x : Nat, {bB} := by sorry"
        mA_body = f"(⟨{v0}, by omega⟩, ⟨{v0 + 1}, by omega⟩, {a} * x + {b})"
        mB_body = f"(⟨{v0 + 1}, by omega⟩, ⟨{v0}, by omega⟩, {a} * x + {b})"
        tasks.append(dict(
            tid=tid, family="D", template="D3", flip=flip,
            tyA=f"Fin {n1} × Fin {n2} × Nat", tyB=f"Fin {n2} × Fin {n1} × Nat",
            pA=pA, pB=pB, stA=stA, stB=stB, sA=sA, sB=sB,
            bA=bA, bB=bB, mA=mA_body, mB=mB_body,
            pf_sound="intro x; dsimp [prog]; omega",
            pf_comp="intro g hg x; have h := hg x; rcases h with ⟨h1, h2, h3⟩; have hb1 := (g x).1.isLt; have hb2 := (g x).2.1.isLt; ext <;> simp [prog] <;> omega",
            pf_msat="intro x; dsimp [mutant]; omega",
            pf_mdiff="refine ⟨0, ?_⟩; intro h; have hv := congrArg (fun p => (p.1.val, p.2.1.val)) h; dsimp [mutant, prog] at hv; simp at hv; omega",
        ))

    # Randomize (A, B) polarity with fixed seed
    rng = random.Random(SEED)
    out = []
    for t in tasks:
        if rng.random() < 0.5:
            t2 = dict(t)
            t2["tyA"], t2["tyB"] = t["tyB"], t["tyA"]
            t2["pA"], t2["pB"] = t["pB"], t["pA"]
            t2["stA"], t2["stB"] = t["stB"], t["stA"]
            t2["sA"], t2["sB"] = t["sB"], t["sA"]
            t2["bA"], t2["bB"] = t["bB"], t["bA"]
            t2["mA"], t2["mB"] = t["mB"], t["mA"]
            if "pf_mdiff_A" in t:
                t2["pf_mdiff_A"], t2["pf_mdiff_B"] = t["pf_mdiff_B"], t["pf_mdiff_A"]
            out.append(t2)
        else:
            out.append(t)
    return out


def verify_task(t: dict) -> tuple[list[dict], list[dict]]:
    tid = t["tid"]
    assert_symmetric(tid, t["pA"], t["pB"], t["sA"], t["sB"])
    bA_g = t["bA"].replace("(prog x)", "(g x)")
    bB_g = t["bB"].replace("(prog x)", "(g x)")
    bB_m = t["bB"].replace("(prog x)", "(mutant x)")
    bA_m = t["bA"].replace("(prog x)", "(mutant x)")
    mdiff_A = t.get("pf_mdiff_A", t["pf_mdiff"])
    mdiff_B = t.get("pf_mdiff_B", t["pf_mdiff"])

    src_A = f"""namespace NS_A
{t["pA"]}
def mutant (x : Nat) : {t["tyA"]} :=
  {t["mA"]}
theorem sound_AA : ∀ x : Nat, {t["bA"]} := by {t["pf_sound"]}
theorem sound_AB : ∀ x : Nat, {t["bB"]} := by {t["pf_sound"]}
theorem comp_AA : ∀ g : Nat → {t["tyA"]}, (∀ x : Nat, {bA_g}) → ∀ x : Nat, g x = prog x := by {t["pf_comp"]}
theorem mut_sat_AB : ∀ x : Nat, {bB_m} := by {t["pf_msat"]}
theorem mut_diff_A : ∃ x : Nat, mutant x ≠ prog x := by {mdiff_A}
#print axioms sound_AA
#print axioms sound_AB
#print axioms comp_AA
#print axioms mut_sat_AB
#print axioms mut_diff_A
end NS_A
"""
    src_B = f"""namespace NS_B
{t["pB"]}
def mutant (x : Nat) : {t["tyB"]} :=
  {t["mB"]}
theorem sound_BB : ∀ x : Nat, {t["bB"]} := by {t["pf_sound"]}
theorem sound_BA : ∀ x : Nat, {t["bA"]} := by {t["pf_sound"]}
theorem comp_BB : ∀ g : Nat → {t["tyB"]}, (∀ x : Nat, {bB_g}) → ∀ x : Nat, g x = prog x := by {t["pf_comp"]}
theorem mut_sat_BA : ∀ x : Nat, {bA_m} := by {t["pf_msat"]}
theorem mut_diff_B : ∃ x : Nat, mutant x ≠ prog x := by {mdiff_B}
#print axioms sound_BB
#print axioms sound_BA
#print axioms comp_BB
#print axioms mut_sat_BA
#print axioms mut_diff_B
end NS_B
"""
    for lbl, src in (("A", src_A), ("B", src_B)):
        rc, out = run_lean_src(src)
        if rc != 0 or not axioms_whitelisted(out, 5):
            raise RuntimeError(f"{tid} {lbl} Lean FAILED (rc={rc}):\n{out}\n---SRC---\n{src}")

    m1, m0 = [], []
    cells = [
        ("A", "S_A", t["pA"], t["stA"], t["sA"], 1),
        ("A", "S_B", t["pA"], t["stA"], t["sB"], 0),
        ("B", "S_B", t["pB"], t["stB"], t["sB"], 1),
        ("B", "S_A", t["pB"], t["stB"], t["sA"], 0),
    ]
    for prog_lbl, spec_lbl, p_txt, st_txt, s_txt, y in cells:
        cid = f"{tid}__{prog_lbl}__{spec_lbl}"
        base = dict(
            id=cid, task=tid, family=t["family"], template=t["template"],
            flip=t["flip"], program=prog_lbl, spec=spec_lbl, y=y,
            sound_verified=True,
        )
        m1.append({**base, "program_text": p_txt, "spec_text": s_txt})
        m0.append({**base, "program_text": st_txt, "spec_text": s_txt})
    return m1, m0


def main():
    rc_t, out_t = run_lean_src("theorem san_t : (2 : Nat) + 2 = 4 := by omega\n#print axioms san_t\n")
    rc_f, _ = run_lean_src("theorem san_f : (2 : Nat) + 2 = 5 := by omega\n")
    if rc_t != 0 or not axioms_whitelisted(out_t, 1) or rc_f == 0:
        raise RuntimeError(f"Lean sanity check failed: rc_t={rc_t} rc_f={rc_f} out={out_t}")

    tasks = make_tasks()
    m1, m0 = [], []
    with cf.ThreadPoolExecutor(max_workers=12) as ex:
        for c1, c0 in ex.map(verify_task, tasks):
            m1.extend(c1)
            m0.extend(c0)

    out1, out0 = E / "results/bank61_frozen.json", E / "results/bank61_m0l.json"
    out1.write_text(json.dumps(m1, indent=2))
    out0.write_text(json.dumps(m0, indent=2))
    uniq_m0 = len({sha(i["program_text"] + "\n" + i["spec_text"]) for i in m0})
    print(f"FROZEN N_tasks={len(tasks)} (W={sum(t['family']=='W' for t in tasks)}, D={sum(t['family']=='D' for t in tasks)}) M1L={len(m1)} M0L={len(m0)} unique_M0L={uniq_m0}")
    print("ALL 144/144 CELLS: LEAN 4.22 SOUND + 72 UNIQUELY COMPLETE + 72 MUTANT-WITNESSED INCOMPLETE (WHITELISTED AXIOMS ONLY)")
    print(f"bank61_frozen.json sha256={sha(out1.read_text())}")
    print(f"bank61_m0l.json    sha256={sha(out0.read_text())}")


if __name__ == "__main__":
    main()
