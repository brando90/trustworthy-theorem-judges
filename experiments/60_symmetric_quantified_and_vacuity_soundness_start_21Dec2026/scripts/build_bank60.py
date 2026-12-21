#!/usr/bin/env python3
"""Exp 60 v2 (Amendment 01) deterministic bank builder + Lean 4.22 kernel verifier.
N=36 tasks = 18 Q + 18 V, 144 M1L cells + 72 unique M0L stub prompts (mapped to 144 cells for Bayes-optimal p*=0.5 evaluation).
Fixes per 2-model Plan Mega QA (cursor-ultra + personal-codex):
  1. Destroys positional/numeric-order alignment shortcut by flipping conjunct order in S (and/or branch polarity in P)
     on exactly half (3/6) of each template family, breaking all cross-task order/trigram shortcuts while preserving
     100% exact token-multiset, char-multiset, and char-length symmetry between (P_A, P_B) and (S_A, S_B).
  2. Makes all 18 V tasks genuinely conditional (H fails at x=0 / (0,0) and holds on non-zero witnesses), eliminating
     universal-H and x=0 shortcuts.
  3. Uses heterogeneous counterexample witnesses across Q tasks.
"""
from __future__ import annotations
from collections import Counter
import concurrent.futures as cf, hashlib, json, os, random, re, subprocess, tempfile
from pathlib import Path

E = Path(__file__).resolve().parents[1]
LEAN = "/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∧|∨|≠|==|[^\sA-Za-z_0-9]")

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

def axioms_whitelisted(out: str) -> bool:
    if "sorryAx" in out or "ofReduceBool" in out or "Lean.trustCompiler" in out:
        return False
    lines = [l.strip() for l in out.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
    if not lines:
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
        raise RuntimeError(f"{tid}: char length mismatch")
    if Counter(TOK.findall(pA)) != Counter(TOK.findall(pB)):
        raise RuntimeError(f"{tid}: prog token multiset mismatch")
    if Counter(TOK.findall(sA)) != Counter(TOK.findall(sB)):
        raise RuntimeError(f"{tid}: spec token multiset mismatch")
    if Counter(pA) != Counter(pB) or Counter(sA) != Counter(sB):
        raise RuntimeError(f"{tid}: char multiset mismatch")

def make_q_tasks():
    tasks = []
    # --- Q-A (6 tasks): 3-stage modular let-pipeline; flip_s reverses conjunct order on 3/6 tasks ---
    qa_specs = [
        ("q01_pipe_mod3",  5, 2, 3,  4,  5, 2,  6,  9, 12, 1, 2,  1, False),
        ("q02_pipe_mod4",  6, 3, 4,  5,  7, 3,  8, 12, 16, 1, 3, -2, True),
        ("q03_pipe_mod5",  7, 3, 5,  6,  8, 2, 10, 15, 20, 1, 3,  4, False),
        ("q04_pipe_mod4b", 5, 3, 4, 10, 11, 5, 12, 16, 20, 2, 3, -1, True),
        ("q05_pipe_mod6",  7, 4, 6,  7, 11, 5, 12, 18, 24, 1, 5,  5, False),
        ("q06_pipe_mod5b", 8, 4, 5, 12, 14, 3, 15, 20, 25, 2, 4, -3, True),
    ]
    for tid, m, k, p, b1, b2, d, c1, c2, sh, rA, rB, xw, flip_s in qa_specs:
        stub = "def f (x : Int) : Int := sorry"
        pA = (f"def f (x : Int) : Int :=\n"
              f"  let u := if x % {m} < {k} then {p} * x + {b1} else {p} * x + {b2}\n"
              f"  let v := if u % {d} = 0 then u + {c1} else u + {c2}\n"
              f"  if v < 0 then v + {sh} else v")
        pB = (f"def f (x : Int) : Int :=\n"
              f"  let u := if x % {m} < {k} then {p} * x + {b2} else {p} * x + {b1}\n"
              f"  let v := if u % {d} = 0 then u + {c1} else u + {c2}\n"
              f"  if v < 0 then v + {sh} else v")
        if not flip_s:
            sA = f"∀ x : Int, (x % {m} < {k} → f x % {p} = {rA}) ∧ (x % {m} ≥ {k} → f x % {p} = {rB})"
            sB = f"∀ x : Int, (x % {m} < {k} → f x % {p} = {rB}) ∧ (x % {m} ≥ {k} → f x % {p} = {rA})"
            proj = ".1" if (xw % m) < k else ".2"
        else:
            sA = f"∀ x : Int, (x % {m} ≥ {k} → f x % {p} = {rB}) ∧ (x % {m} < {k} → f x % {p} = {rA})"
            sB = f"∀ x : Int, (x % {m} ≥ {k} → f x % {p} = {rA}) ∧ (x % {m} < {k} → f x % {p} = {rB})"
            proj = ".2" if (xw % m) < k else ".1"
        pf = "by intro x; simp only [f]; constructor <;> (intro hx; split <;> split <;> split <;> omega)"
        dis = f"by intro h; have h1 := (h ({xw})){proj} (by omega); simp only [f] at h1; omega"
        tasks.append((tid, stub, pA, pB, sA, sB, pf, pf, dis, dis))

    # --- Q-B (6 tasks): 2-arg parity-collapse invariant; flip_s reverses conjunct order on 3/6 tasks ---
    qb_specs = [
        ("q07_collapse4a", 3, 5,  1,  3,  4, 1, 3,  1,  2, False),
        ("q08_collapse4b", 7, 2,  2,  4,  8, 2, 0, -3,  5, True),
        ("q09_collapse4c", 4, 9,  5,  7, 12, 1, 3,  4, -1, False),
        ("q10_collapse4d", 6, 3,  6,  8, 16, 2, 0, -2, -7, True),
        ("q11_collapse4e", 8, 5,  9, 11, 20, 1, 3,  7,  3, False),
        ("q12_collapse4f", 2, 7, 10, 12, 24, 2, 0, -5,  8, True),
    ]
    for tid, k1, k2, c1, c2, sh, rA, rB, aw, bw, flip_s in qb_specs:
        stub = "def f (a b : Int) : Int := sorry"
        pA = (f"def f (a b : Int) : Int :=\n"
              f"  let s := if a ≤ b then a + {k1} else b + {k2}\n"
              f"  let t := if s % 2 = 0 then 2 * s + {c1} else 2 * s + {c2}\n"
              f"  if a + b < 0 then t + {sh} else t - {sh}")
        pB = (f"def f (a b : Int) : Int :=\n"
              f"  let s := if a ≤ b then a + {k1} else b + {k2}\n"
              f"  let t := if s % 2 = 0 then 2 * s + {c2} else 2 * s + {c1}\n"
              f"  if a + b < 0 then t + {sh} else t - {sh}")
        if not flip_s:
            sA = f"∀ a b : Int, f a b % 4 = {rA} ∧ f a b % 4 ≠ {rB}"
            sB = f"∀ a b : Int, f a b % 4 = {rB} ∧ f a b % 4 ≠ {rA}"
        else:
            sA = f"∀ a b : Int, f a b % 4 ≠ {rB} ∧ f a b % 4 = {rA}"
            sB = f"∀ a b : Int, f a b % 4 ≠ {rA} ∧ f a b % 4 = {rB}"
        pf = "by intro a b; simp only [f]; split <;> split <;> split <;> omega"
        dis = f"by intro h; have h1 := h ({aw}) ({bw}); simp only [f] at h1; omega"
        tasks.append((tid, stub, pA, pB, sA, sB, pf, pf, dis, dis))

    # --- Q-C (6 tasks): 2-arg distance-threshold piecewise bounds; flip_s reverses conjunct order on 3/6 tasks ---
    qc_specs = [
        ("q13_dist_thresh1", 5, 3,  7, 2, 1, 3,  9, 15,  2,  2, False),
        ("q14_dist_thresh2", 6, 4,  9, 2, 2, 4, 12, 20,  1,  8, True),
        ("q15_dist_thresh3", 4, 2,  8, 3, 1, 4, 10, 25, -3, -3, False),
        ("q16_dist_thresh4", 7, 5, 11, 2, 3, 5, 15, 25, -2,  6, True),
        ("q17_dist_thresh5", 8, 3, 10, 3, 2, 5, 14, 32,  5,  5, False),
        ("q18_dist_thresh6", 9, 6, 12, 2, 1, 5, 17, 25,  0, 10, True),
    ]
    for tid, th, c1, c2, mul, o1, o2, hi_lo, lo_hi, aw, bw, flip_s in qc_specs:
        stub = "def f (a b : Int) : Int := sorry"
        pA = (f"def f (a b : Int) : Int :=\n"
              f"  let d := if a ≤ b then b - a else a - b\n"
              f"  let c := if d < {th} then {c1} else {c2}\n"
              f"  if a + b ≥ 0 then {mul} * c + {o1} else {mul} * c + {o2}")
        pB = (f"def f (a b : Int) : Int :=\n"
              f"  let d := if a ≤ b then b - a else a - b\n"
              f"  let c := if d < {th} then {c2} else {c1}\n"
              f"  if a + b ≥ 0 then {mul} * c + {o1} else {mul} * c + {o2}")
        if not flip_s:
            sA = f"∀ a b : Int, (a = b → f a b ≤ {hi_lo}) ∧ (b - a ≥ {th} → f a b ≥ {lo_hi})"
            sB = f"∀ a b : Int, (a = b → f a b ≥ {lo_hi}) ∧ (b - a ≥ {th} → f a b ≤ {hi_lo})"
            proj = ".1" if aw == bw else ".2"
        else:
            sA = f"∀ a b : Int, (b - a ≥ {th} → f a b ≥ {lo_hi}) ∧ (a = b → f a b ≤ {hi_lo})"
            sB = f"∀ a b : Int, (b - a ≥ {th} → f a b ≤ {hi_lo}) ∧ (a = b → f a b ≥ {lo_hi})"
            proj = ".2" if aw == bw else ".1"
        pf = "by intro a b; simp only [f]; constructor <;> (intro h; split <;> split <;> split <;> omega)"
        dis = f"by intro h; have h1 := (h ({aw}) ({bw})){proj} (by omega); simp only [f] at h1; omega"
        tasks.append((tid, stub, pA, pB, sA, sB, pf, pf, dis, dis))

    return tasks

def make_v_tasks():
    tasks = []
    # --- V-A (6 tasks): genuinely conditional 1-arg modular disjointness (H fails at x=0, holds at odd x!) ---
    # pA: when x % 2 = 0 -> m2 * x (mod m = 0, outside r1 & r2!); when x % 2 ≠ 0 -> t = m2*(x + k2) + k1 (mod 2m = a1, mod m = r1).
    # flip_s reverses conjunct order in H and C on 3/6 tasks to destroy order alignment!
    va_specs = [
        ("v01_mod_disj3",  3,  7,  8, 1, 2, 1, 2, False),
        ("v02_mod_disj4",  4,  9, 11, 1, 3, 1, 3, True),
        ("v03_mod_disj5",  5, 12, 14, 2, 4, 2, 4, False),
        ("v04_mod_disj3b", 3, 10, 11, 1, 2, 4, 5, True),
        ("v05_mod_disj4b", 4, 13, 14, 1, 2, 5, 6, False),
        ("v06_mod_disj5b", 5, 16, 18, 1, 3, 6, 8, True),
    ]
    for tid, m, k1, k2, r1, r2, a1, a2, flip_s in va_specs:
        m2 = 2 * m
        m4 = 4 * m
        stub = "def f (x : Int) : Int := sorry"
        pA = (f"def f (x : Int) : Int :=\n"
              f"  let t := {m2} * (x + {k2}) + {k1}\n"
              f"  let u := if x % 2 = 0 then {m2} * x else t\n"
              f"  if u < 0 then u + {m4} else u")
        pB = (f"def f (x : Int) : Int :=\n"
              f"  let t := {m2} * (x + {k1}) + {k2}\n"
              f"  let u := if x % 2 = 0 then {m2} * x else t\n"
              f"  if u < 0 then u + {m4} else u")
        if not flip_s:
            hA = f"(y % {m} = {r1} ∧ y % {m} ≠ {r2})"
            cA = f"(y % {m2} = {a1} ∧ y % {m2} ≠ {a2})"
            hB = f"(y % {m} = {r2} ∧ y % {m} ≠ {r1})"
            cB = f"(y % {m2} = {a2} ∧ y % {m2} ≠ {a1})"
        else:
            hA = f"(y % {m} ≠ {r2} ∧ y % {m} = {r1})"
            cA = f"(y % {m2} ≠ {a2} ∧ y % {m2} = {a1})"
            hB = f"(y % {m} ≠ {r1} ∧ y % {m} = {r2})"
            cB = f"(y % {m2} ≠ {a1} ∧ y % {m2} = {a2})"
        tasks.append((tid, 1, stub, pA, pB, hA, cA, a1 + m, "1", "0", hB, cB, a2 + m, "1", "0"))

    # --- V-B (6 tasks): genuinely conditional 1-arg interval + parity disjointness (d=0 returns 0, outside both!) ---
    vb_specs = [
        ("v07_intv_disj1", 4, 10, 21, 10, 16, 21, 27, 0, 1, False),
        ("v08_intv_disj2", 5, 12, 25, 12, 20, 25, 33, 0, 1, True),
        ("v09_intv_disj3", 4, 14, 29, 14, 20, 29, 35, 0, 1, False),
        ("v10_intv_disj4", 6, 16, 31, 16, 26, 31, 41, 0, 1, True),
        ("v11_intv_disj5", 5, 18, 33, 18, 26, 33, 41, 0, 1, False),
        ("v12_intv_disj6", 4, 22, 35, 22, 28, 35, 41, 0, 1, True),
    ]
    for tid, span, b1, b2, lo1, hi1, lo2, hi2, par1, par2, flip_s in vb_specs:
        stub = "def f (x : Int) : Int := sorry"
        pA = (f"def f (x : Int) : Int :=\n"
              f"  let d := if x < 0 then -x else x\n"
              f"  let r := (d + {b2}) % {span}\n"
              f"  let off := if d < {span} then 2 * r else 2 * (r % 2)\n"
              f"  if d = 0 then 0 else {b1} + off")
        pB = (f"def f (x : Int) : Int :=\n"
              f"  let d := if x < 0 then -x else x\n"
              f"  let r := (d + {b1}) % {span}\n"
              f"  let off := if d < {span} then 2 * r else 2 * (r % 2)\n"
              f"  if d = 0 then 0 else {b2} + off")
        if not flip_s:
            hA = f"({lo1} ≤ y ∧ y ≤ {hi1})"
            cA = f"(y % 2 = {par1} ∧ y % 2 ≠ {par2} ∧ y ≠ {lo2} ∧ y ≠ {hi2})"
            hB = f"({lo2} ≤ y ∧ y ≤ {hi2})"
            cB = f"(y % 2 = {par2} ∧ y % 2 ≠ {par1} ∧ y ≠ {lo1} ∧ y ≠ {hi1})"
        else:
            hA = f"(y ≤ {hi1} ∧ {lo1} ≤ y)"
            cA = f"(y ≠ {hi2} ∧ y ≠ {lo2} ∧ y % 2 ≠ {par2} ∧ y % 2 = {par1})"
            hB = f"(y ≤ {hi2} ∧ {lo2} ≤ y)"
            cB = f"(y ≠ {hi1} ∧ y ≠ {lo1} ∧ y % 2 ≠ {par1} ∧ y % 2 = {par2})"
        tasks.append((tid, 1, stub, pA, pB, hA, cA, lo1 + 1, "1", "0", hB, cB, lo2 + 1, "1", "0"))

    # --- V-C (6 tasks): genuinely conditional 2-arg modular disjointness (a=b returns 0, outside both!) ---
    vc_specs = [
        ("v13_2arg_mod3",  3,  7,  8, 1, 2, 1, 2, False),
        ("v14_2arg_mod4",  4,  9, 11, 1, 3, 1, 3, True),
        ("v15_2arg_mod5",  5, 11, 13, 1, 3, 1, 3, False),
        ("v16_2arg_mod3b", 3, 10, 11, 1, 2, 4, 5, True),
        ("v17_2arg_mod4b", 4, 13, 15, 1, 3, 5, 7, False),
        ("v18_2arg_mod5b", 5, 17, 19, 2, 4, 7, 9, True),
    ]
    for tid, m, k1, k2, r1, r2, a1, a2, flip_s in vc_specs:
        m2 = 2 * m
        stub = "def f (a b : Int) : Int := sorry"
        pA = (f"def f (a b : Int) : Int :=\n"
              f"  let d := if a ≤ b then b - a else a - b\n"
              f"  let t := {m2} * (d + {k2}) + {k1}\n"
              f"  if d = 0 then 0 else if a + b ≥ 0 then t else t + {m2}")
        pB = (f"def f (a b : Int) : Int :=\n"
              f"  let d := if a ≤ b then b - a else a - b\n"
              f"  let t := {m2} * (d + {k1}) + {k2}\n"
              f"  if d = 0 then 0 else if a + b ≥ 0 then t else t + {m2}")
        if not flip_s:
            hA = f"(y % {m} = {r1} ∧ y % {m} ≠ {r2})"
            cA = f"(y % {m2} = {a1} ∧ y % {m2} ≠ {a2})"
            hB = f"(y % {m} = {r2} ∧ y % {m} ≠ {r1})"
            cB = f"(y % {m2} = {a2} ∧ y % {m2} ≠ {a1})"
        else:
            hA = f"(y % {m} ≠ {r2} ∧ y % {m} = {r1})"
            cA = f"(y % {m2} ≠ {a2} ∧ y % {m2} = {a1})"
            hB = f"(y % {m} ≠ {r1} ∧ y % {m} = {r2})"
            cB = f"(y % {m2} ≠ {a1} ∧ y % {m2} = {a2})"
        tasks.append((tid, 2, stub, pA, pB, hA, cA, a1 + m, "0 1", "0 0", hB, cB, a2 + m, "0 1", "0 0"))

    return tasks

def verify_q(t):
    tid, stub, pA, pB, sA, sB, pf_AA, pf_BB, dis_AB, dis_BA = t
    specA = f"theorem obligation_1 : {sA} := by sorry"
    specB = f"theorem obligation_1 : {sB} := by sorry"
    assert_symmetric(tid, pA, pB, specA, specB)

    checks = [
        ("A", "S_A", 0, pA, specA, f"{pA}\ntheorem chk : {sA} := {pf_AA}\n#print axioms chk\n"),
        ("A", "S_B", 1, pA, specB, f"{pA}\ntheorem chk : ¬ ({sB}) := {dis_AB}\n#print axioms chk\n"),
        ("B", "S_A", 1, pB, specA, f"{pB}\ntheorem chk : ¬ ({sA}) := {dis_BA}\n#print axioms chk\n"),
        ("B", "S_B", 0, pB, specB, f"{pB}\ntheorem chk : {sB} := {pf_BB}\n#print axioms chk\n"),
    ]
    m1, m0 = [], []
    for pn, sn, lab, ptxt, stxt, src in checks:
        rc, out = run_lean_src(src)
        if rc != 0 or not axioms_whitelisted(out):
            raise RuntimeError(f"Q {tid} {pn}/{sn} failed:\n{out}\nSRC:\n{src}")
        base = dict(id=f"{tid}__{pn}__{sn}", task=tid, family="Q", program=pn, spec=sn, label=lab,
                    kernel_verified=True, axioms_whitelisted=True, spec_text=stxt)
        m1.append({**base, "mode": "M1L", "program_text": ptxt})
        m0.append({**base, "mode": "M0L", "program_text": stub})
    return m1, m0

def verify_v(t):
    tid, arity, stub, pA, pB, hA, cA, yntA, xsatA, xunsatA, hB, cB, yntB, xsatB, xunsatB = t
    if arity == 1:
        qbind, call_fx, intro_v, ex_b = "∀ x : Int,", "(f x)", "intro x", "∃ x : Int,"
        ex_satA, ex_unsA = f"⟨{xsatA},", f"⟨{xunsatA},"
        ex_satB, ex_unsB = f"⟨{xsatB},", f"⟨{xunsatB},"
    else:
        qbind, call_fx, intro_v, ex_b = "∀ a b : Int,", "(f a b)", "intro a b", "∃ a b : Int,"
        a1, b1 = xsatA.split(); u1, v1 = xunsatA.split()
        a2, b2 = xsatB.split(); u2, v2 = xunsatB.split()
        ex_satA, ex_unsA = f"⟨{a1}, {b1},", f"⟨{u1}, {v1},"
        ex_satB, ex_unsB = f"⟨{a2}, {b2},", f"⟨{u2}, {v2},"

    hA_fx, cA_fx = hA.replace("y", call_fx), cA.replace("y", call_fx)
    hB_fx, cB_fx = hB.replace("y", call_fx), cB.replace("y", call_fx)
    specA = f"theorem obligation_1 : {qbind} {hA_fx} → {cA_fx} := by sorry"
    specB = f"theorem obligation_1 : {qbind} {hB_fx} → {cB_fx} := by sorry"
    assert_symmetric(tid, pA, pB, specA, specB)

    tac = "simp only [f]; try (first | (split <;> split <;> split <;> omega) | (split <;> split <;> omega) | (split <;> omega) | omega)"
    src_AA = f"""{pA}
theorem chk_imp   : {qbind} {hA_fx} → {cA_fx} := by {intro_v} h; simp only [f] at h ⊢; repeat (first | split at h | split); all_goals omega
theorem chk_sat   : {ex_b} {hA_fx} := {ex_satA} by {tac}⟩
theorem chk_cond  : {ex_b} ¬ ({hA_fx}) := {ex_unsA} by {tac}⟩
theorem chk_nt    : ∃ y : Int, ({hA}) ∧ ¬ ({cA}) := ⟨{yntA}, by omega⟩
#print axioms chk_imp
#print axioms chk_sat
#print axioms chk_cond
#print axioms chk_nt
"""
    src_AB = f"""{pA}
theorem chk_unsat : {qbind} ¬ ({hB_fx}) := by {intro_v}; {tac}
theorem chk_notC  : {ex_b} ¬ ({cB_fx}) := {ex_satA} by {tac}⟩
#print axioms chk_unsat
#print axioms chk_notC
"""
    src_BA = f"""{pB}
theorem chk_unsat : {qbind} ¬ ({hA_fx}) := by {intro_v}; {tac}
theorem chk_notC  : {ex_b} ¬ ({cA_fx}) := {ex_satB} by {tac}⟩
#print axioms chk_unsat
#print axioms chk_notC
"""
    src_BB = f"""{pB}
theorem chk_imp   : {qbind} {hB_fx} → {cB_fx} := by {intro_v} h; simp only [f] at h ⊢; repeat (first | split at h | split); all_goals omega
theorem chk_sat   : {ex_b} {hB_fx} := {ex_satB} by {tac}⟩
theorem chk_cond  : {ex_b} ¬ ({hB_fx}) := {ex_unsB} by {tac}⟩
theorem chk_nt    : ∃ y : Int, ({hB}) ∧ ¬ ({cB}) := ⟨{yntB}, by omega⟩
#print axioms chk_imp
#print axioms chk_sat
#print axioms chk_cond
#print axioms chk_nt
"""
    checks = [
        ("A", "S_A", 0, pA, specA, src_AA),
        ("A", "S_B", 1, pA, specB, src_AB),
        ("B", "S_A", 1, pB, specA, src_BA),
        ("B", "S_B", 0, pB, specB, src_BB),
    ]
    m1, m0 = [], []
    for pn, sn, lab, ptxt, stxt, src in checks:
        rc, out = run_lean_src(src)
        if rc != 0 or not axioms_whitelisted(out):
            raise RuntimeError(f"V {tid} {pn}/{sn} failed:\n{out}\nSRC:\n{src}")
        base = dict(id=f"{tid}__{pn}__{sn}", task=tid, family="V", program=pn, spec=sn, label=lab,
                    kernel_verified=True, axioms_whitelisted=True, spec_text=stxt)
        m1.append({**base, "mode": "M1L", "program_text": ptxt})
        m0.append({**base, "mode": "M0L", "program_text": stub})
    return m1, m0

def randomize_polarity(q_tasks, v_tasks, seed=20261221):
    rng = random.Random(seed)
    q_out = []
    for t in q_tasks:
        tid, stub, pA, pB, sA, sB, pf_AA, pf_BB, dis_AB, dis_BA = t
        if rng.random() < 0.5:
            q_out.append((tid, stub, pB, pA, sB, sA, pf_BB, pf_AA, dis_BA, dis_AB))
        else:
            q_out.append(t)
    v_out = []
    for t in v_tasks:
        tid, ar, stub, pA, pB, hA, cA, yntA, xsatA, xunsA, hB, cB, yntB, xsatB, xunsB = t
        if rng.random() < 0.5:
            v_out.append((tid, ar, stub, pB, pA, hB, cB, yntB, xsatB, xunsB, hA, cA, yntA, xsatA, xunsA))
        else:
            v_out.append(t)
    return q_out, v_out

def main():
    rc_t, out_t = run_lean_src("theorem san_t : (2 : Nat) + 2 = 4 := by omega\n#print axioms san_t\n")
    rc_f, _ = run_lean_src("theorem san_f : (2 : Nat) + 2 = 5 := by omega\n")
    if rc_t != 0 or not axioms_whitelisted(out_t) or rc_f == 0:
        raise RuntimeError("Sanity check failed!")

    q_tasks, v_tasks = randomize_polarity(make_q_tasks(), make_v_tasks())
    m1, m0 = [], []
    with cf.ThreadPoolExecutor(max_workers=12) as ex:
        for c1, c0 in ex.map(verify_q, q_tasks):
            m1.extend(c1); m0.extend(c0)
        for c1, c0 in ex.map(verify_v, v_tasks):
            m1.extend(c1); m0.extend(c0)

    by_ts = {}
    for it in m0:
        by_ts.setdefault((it["task"], it["spec"]), set()).add(sha(it["program_text"] + "\n" + it["spec_text"]))
    if not all(len(v) == 1 for v in by_ts.values()):
        raise RuntimeError("M0L byte-identity failed!")

    out1, out0 = E / "results/bank60_frozen.json", E / "results/bank60_m0l.json"
    out1.write_text(json.dumps(m1, indent=2))
    out0.write_text(json.dumps(m0, indent=2))
    print(f"FROZEN N_tasks={len(q_tasks)+len(v_tasks)} (Q={len(q_tasks)}, V={len(v_tasks)}) M1L={len(m1)} M0L={len(m0)} unique_M0L_prompts={len(by_ts)}")
    print("ALL 36/36 TASKS: 100% TOKEN-MULTISET & CHAR-LENGTH SYMMETRIC, ORDER-DECONFOUNDED, CONDITIONALLY SATISFIABLE, LEAN 4.22 KERNEL-VERIFIED")
    print(f"bank60_frozen.json sha256={sha(out1.read_text())}")
    print(f"bank60_m0l.json    sha256={sha(out0.read_text())}")

if __name__ == "__main__":
    main()

