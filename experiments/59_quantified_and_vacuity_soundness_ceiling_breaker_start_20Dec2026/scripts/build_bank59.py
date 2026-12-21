#!/usr/bin/env python3
"""Exp 59 deterministic bank builder + Lean 4.22 kernel verifier (trusted-axiom whitelist only).
N=32 tasks = 16 Sub-family Q (quantified forall soundness) + 16 Sub-family V (crossed program-dependent vacuity).
128 M1L cells + 128 byte-identical M0L stub cells.
"""
from __future__ import annotations
import concurrent.futures as cf, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

E = Path(__file__).resolve().parents[1]
LEAN = "/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

Q_TASKS = [
    ("q01_clamp_neg", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x < 0 then 0 else if x > 10 then 10 else x",
     "def f (x : Int) : Int := if x < 1 then 1 else if x > 10 then 10 else x",
     "∀ x : Int, x ≤ 0 → f x ≤ 0",
     "∀ x : Int, x ≤ 0 → f x ≥ 1",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro h; have := h 0 (by omega); simp [f] at this",
     "by intro h; have := h 0 (by omega); simp [f] at this"),

    ("q02_abs_shift", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x ≥ 0 then x + 2 else -x + 2",
     "def f (x : Int) : Int := if x > 0 then x + 2 else -x + 1",
     "∀ x : Int, f x ≥ 2",
     "∀ x : Int, f x ≤ 1 ∨ x ≠ 0",
     "by intro x; simp [f]; split <;> omega",
     "by intro x; by_cases hx : x = 0; left; simp [f, hx]; right; exact hx",
     "by intro h; rcases h 0 with h1 | h2; simp [f] at h1; exact h2 rfl",
     "by intro h; have := h 0; simp [f] at this"),

    ("q03_boundary_step", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x < 5 then x + 1 else x + 3",
     "def f (x : Int) : Int := if x ≤ 5 then x + 1 else x + 3",
     "∀ x : Int, x ≥ 5 → f x ≥ x + 3",
     "∀ x : Int, x ≤ 5 → f x ≤ x + 1",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro h; have := h 5 (by omega); simp [f] at this",
     "by intro h; have := h 5 (by omega); simp [f] at this"),

    ("q04_sign_prod", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x ≤ 0 then -x else x",
     "def f (x : Int) : Int := if x < 0 then -x else x - 1",
     "∀ x : Int, f x ≥ 0",
     "∀ x : Int, x ≥ 0 → f x < x",
     "by intro x; simp [f]; split <;> omega",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro h; have := h 0 (by omega); simp [f] at this",
     "by intro h; have := h 0; simp [f] at this"),

    ("q05_parity_double", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x % 2 = 0 then x else x + 1",
     "def f (x : Int) : Int := if x % 2 = 0 then x + 1 else x",
     "∀ x : Int, f x % 2 = 0",
     "∀ x : Int, f x % 2 = 1",
     "by intro x; simp [f]; split <;> omega",
     "by intro x; simp [f]; split <;> omega",
     "by intro h; have := h 0; simp [f] at this",
     "by intro h; have := h 0; simp [f] at this"),

    ("q06_pair_max", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int := if a ≤ b then b else a",
     "def f (a b : Int) : Int := if a < b then a else b",
     "∀ a b : Int, f a b ≥ a ∧ f a b ≥ b",
     "∀ a b : Int, f a b ≤ a ∧ f a b ≤ b",
     "by intro a b; simp [f]; split <;> omega",
     "by intro a b; simp [f]; split <;> omega",
     "by intro h; have := h 0 1; simp [f] at this",
     "by intro h; have := h 0 1; simp [f] at this"),

    ("q07_neg_mirror", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x < 0 then 0 - x else x",
     "def f (x : Int) : Int := if x < 0 then x else 0 - x",
     "∀ x : Int, f x ≥ 0",
     "∀ x : Int, f x ≤ 0",
     "by intro x; simp [f]; split <;> omega",
     "by intro x; simp [f]; split <;> omega",
     "by intro h; have := h 1; simp [f] at this",
     "by intro h; have := h 2; simp [f] at this"),

    ("q08_mod3_bump", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := x - (x % 3)",
     "def f (x : Int) : Int := x - (x % 3) + 1",
     "∀ x : Int, f x % 3 = 0",
     "∀ x : Int, f x % 3 = 1",
     "by intro x; simp [f]; try omega",
     "by intro x; simp [f]; try omega",
     "by intro h; have := h 0; simp [f] at this",
     "by intro h; have := h 0; simp [f] at this"),

    ("q09_monotone_gap", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x ≤ 3 then 2 * x else 2 * x + 1",
     "def f (x : Int) : Int := if x < 3 then 2 * x else 2 * x + 1",
     "∀ x : Int, x ≤ 3 → f x % 2 = 0",
     "∀ x : Int, x ≥ 3 → f x % 2 = 1",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro x hx; simp [f]; split <;> omega",
     "by intro h; have := h 3 (by omega); simp [f] at this",
     "by intro h; have := h 3 (by omega); simp [f] at this"),

    ("q10_diff_bound", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int := if a ≥ b then a - b else b - a",
     "def f (a b : Int) : Int := if a ≥ b then b - a else a - b",
     "∀ a b : Int, f a b ≥ 0 ∧ f a b = f b a",
     "∀ a b : Int, f a b ≤ 0 ∧ f a b = f b a",
     "by intro a b; simp [f]; split <;> split <;> omega",
     "by intro a b; simp [f]; split <;> split <;> omega",
     "by intro h; have := h 1 0; simp [f] at this",
     "by intro h; have := h 1 0; simp [f] at this"),

    ("q11_zero_guard", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x = 0 then 1 else if x > 0 then x else -x",
     "def f (x : Int) : Int := if x = 0 then 0 else if x > 0 then x else -x",
     "∀ x : Int, f x ≥ 1",
     "∀ x : Int, x = 0 → f x = 0",
     "by intro x; simp [f]; split; omega; split <;> omega",
     "by intro x hx; simp [f, hx]",
     "by intro h; have := h 0 rfl; simp [f] at this",
     "by intro h; have := h 0; simp [f] at this"),

    ("q12_list_len_add", "def f (xs : List Int) : Nat := sorry",
     "def f (xs : List Int) : Nat := xs.length + 1",
     "def f (xs : List Int) : Nat := xs.length - 1",
     "∀ xs : List Int, f xs ≥ 1",
     "∀ xs : List Int, f xs ≤ xs.length",
     "by intro xs; simp [f]",
     "by intro xs; simp [f]; try omega",
     "by intro h; have := h []; simp [f] at this",
     "by intro h; have := h []; simp [f] at this"),

    ("q13_list_head_def", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int := match xs with | [] => 0 | x :: _ => if x ≥ 0 then x else -x",
     "def f (xs : List Int) : Int := match xs with | [] => -1 | x :: _ => if x ≥ 0 then x else -x",
     "∀ xs : List Int, f xs ≥ 0",
     "∀ xs : List Int, xs = [] → f xs < 0",
     "by intro xs; cases xs <;> simp [f]; split <;> omega",
     "by intro xs hx; subst hx; simp [f]",
     "by intro h; have := h [] rfl; simp [f] at this",
     "by intro h; have := h []; simp [f] at this"),

    ("q14_twice_floor", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := 2 * (x / 2)",
     "def f (x : Int) : Int := 2 * (x / 2) + 1",
     "∀ x : Int, f x ≤ x",
     "∀ x : Int, f x ≥ x",
     "by intro x; simp [f]; try omega",
     "by intro x; simp [f]; try omega",
     "by intro h; have := h 1; simp [f] at this",
     "by intro h; have := h 2; simp [f] at this"),

    ("q15_clip_hi", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int := if x > 7 then 7 else x",
     "def f (x : Int) : Int := if x < 7 then 7 else x",
     "∀ x : Int, f x ≤ 7 ∧ f x ≤ x",
     "∀ x : Int, f x ≥ 7 ∧ f x ≥ x",
     "by intro x; simp [f]; split <;> omega",
     "by intro x; simp [f]; split <;> omega",
     "by intro h; have := h 0; simp [f] at this",
     "by intro h; have := h 0; simp [f] at this"),

    ("q16_sum_ord", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int := if a + b ≥ 0 then a + b else 0",
     "def f (a b : Int) : Int := if a + b ≤ 0 then a + b else 0",
     "∀ a b : Int, f a b ≥ 0 ∧ f a b ≥ a + b",
     "∀ a b : Int, f a b ≤ 0 ∧ f a b ≤ a + b",
     "by intro a b; simp [f]; split <;> omega",
     "by intro a b; simp [f]; split <;> omega",
     "by intro h; have := h 1 1; simp [f] at this",
     "by intro h; have := h 1 1; simp [f] at this"),
]

V_SPECS = [
    ("v01_mod4_parity", "4 * x + 2", "4 * x + 1",
     "y % 2 = 0", "y % 4 = 2", 0, 0,
     "y % 2 = 1", "y % 4 = 1", 3, 0),

    ("v02_mod6_even", "6 * x + 2", "6 * x + 3",
     "y % 2 = 0", "y % 6 = 2", 0, 0,
     "y % 2 = 1", "y % 6 = 3", 1, 0),

    ("v03_mod6_mod3", "6 * x + 1", "6 * x + 5",
     "y % 3 = 1", "y % 6 = 1", 4, 0,
     "y % 3 = 2", "y % 6 = 5", 2, 0),

    ("v04_mod8_rem", "8 * x + 2", "8 * x + 3",
     "y % 4 = 2", "y % 8 = 2", 6, 0,
     "y % 4 = 3", "y % 8 = 3", 7, 0),

    ("v05_mod10_dig", "10 * x + 4", "10 * x + 7",
     "y % 5 = 4", "y % 10 = 4", 9, 0,
     "y % 5 = 2", "y % 10 = 7", 2, 0),

    ("v06_range_pos_neg", "if x ≥ 0 then 2 * x + 10 else 10 - 2 * x", "if x ≥ 0 then -2 * x - 10 else 2 * x - 10",
     "y ≥ 0", "y ≥ 10", 0, 0,
     "y < 0", "y ≤ -10", -1, 0),

    ("v07_range_hi_lo", "if x ≥ 0 then 3 * x + 12 else 12 - 3 * x", "if x ≥ 0 then -3 * x - 12 else 3 * x - 12",
     "y ≥ 5", "y ≥ 12", 5, 0,
     "y ≤ -5", "y ≤ -12", -5, 0),

    ("v08_abs_even_odd", "if x ≥ 0 then 4 * x + 6 else 6 - 4 * x", "if x ≥ 0 then 4 * x + 7 else 7 - 4 * x",
     "y % 2 = 0", "y % 4 = 2 ∧ y ≥ 6", 0, 0,
     "y % 2 = 1", "y % 4 = 3 ∧ y ≥ 7", 1, 0),

    ("v09_mod12_split", "12 * x + 4", "12 * x + 5",
     "y % 4 = 0", "y % 12 = 4", 0, 0,
     "y % 4 = 1", "y % 12 = 5", 1, 0),

    ("v10_mod9_split", "9 * x + 4", "9 * x + 8",
     "y % 3 = 1", "y % 9 = 4", 1, 0,
     "y % 3 = 2", "y % 9 = 8", 2, 0),

    ("v11_shift_bound", "if x < 0 then 15 - x else x + 15", "if x < 0 then x - 15 else -x - 15",
     "y ≥ 2", "y ≥ 15", 2, 0,
     "y ≤ -2", "y ≤ -15", -2, 0),

    ("v12_mod6_four_five", "6 * x + 4", "6 * x + 5",
     "y % 3 = 1", "y % 6 = 4", 1, 0,
     "y % 3 = 2", "y % 6 = 5", 2, 0),

    ("v13_mod8_six_seven", "8 * x + 6", "8 * x + 7",
     "y % 4 = 2", "y % 8 = 6", 2, 0,
     "y % 4 = 3", "y % 8 = 7", 3, 0),

    ("v14_mod10_two_three", "10 * x + 2", "10 * x + 3",
     "y % 5 = 2", "y % 10 = 2", 7, 0,
     "y % 5 = 3", "y % 10 = 3", 8, 0),

    ("v15_clamp_high_low", "if x ≥ 20 then x else 20", "if x ≤ -20 then x else -20",
     "y ≥ 10", "y ≥ 20", 10, 0,
     "y ≤ -10", "y ≤ -20", -10, 0),

    ("v16_mod12_two_three", "12 * x + 2", "12 * x + 3",
     "y % 6 = 2", "y % 12 = 2", 8, 0,
     "y % 6 = 3", "y % 12 = 3", 9, 0),
]

def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()

def run_lean_src(src: str, timeout: int = 30) -> tuple[int, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src); path = tf.name
    try:
        p = subprocess.run([LEAN, path], capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    finally:
        try: os.unlink(path)
        except OSError: pass

def axioms_whitelisted(out: str) -> bool:
    if "error:" in out: return False
    found_any = False
    for line in out.splitlines():
        if "does not depend on any axioms" in line:
            found_any = True; continue
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            found_any = True
            axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
            if not axs.issubset(ALLOWED_AXIOMS):
                return False
    return found_any

def verify_q(t):
    tid, stub, pA, pB, sA, sB, pf_AA, pf_BB, ref_AB, ref_BA = t
    specA = f"theorem obligation_1 : {sA} := by sorry"
    specB = f"theorem obligation_1 : {sB} := by sorry"
    checks = [
        ("A", "S_A", 0, pA, specA, f"{pA}\ntheorem chk : {sA} := {pf_AA}\n#print axioms chk\n"),
        ("A", "S_B", 1, pA, specB, f"{pA}\ntheorem chk : ¬ ({sB}) := {ref_AB}\n#print axioms chk\n"),
        ("B", "S_A", 1, pB, specA, f"{pB}\ntheorem chk : ¬ ({sA}) := {ref_BA}\n#print axioms chk\n"),
        ("B", "S_B", 0, pB, specB, f"{pB}\ntheorem chk : {sB} := {pf_BB}\n#print axioms chk\n"),
    ]
    m1, m0 = [], []
    for pn, sn, lab, ptxt, stxt, src in checks:
        rc, out = run_lean_src(src)
        assert rc == 0 and axioms_whitelisted(out), f"Q {tid} {pn}/{sn} failed:\n{out}"
        base = dict(id=f"{tid}__{pn}__{sn}", task=tid, family="Q", program=pn, spec=sn, label=lab,
                    kernel_verified=True, axioms_whitelisted=True, spec_text=stxt)
        m1.append({**base, "mode": "M1L", "program_text": ptxt})
        m0.append({**base, "mode": "M0L", "program_text": stub})
    return m1, m0

def verify_v(t):
    tid, bA, bB, hA, cA, yntA, xsatA, hB, cB, yntB, xsatB = t
    stub = "def f (x : Int) : Int := sorry"
    pA = f"def f (x : Int) : Int := {bA}"
    pB = f"def f (x : Int) : Int := {bB}"
    hA_fx, cA_fx = hA.replace("y", "(f x)"), cA.replace("y", "(f x)")
    hB_fx, cB_fx = hB.replace("y", "(f x)"), cB.replace("y", "(f x)")
    specA = f"theorem obligation_1 : ∀ x : Int, {hA_fx} → {cA_fx} := by sorry"
    specB = f"theorem obligation_1 : ∀ x : Int, {hB_fx} → {cB_fx} := by sorry"

    src_AA = f"""{pA}
theorem chk_imp : ∀ x : Int, {hA_fx} → {cA_fx} := by intro x _; simp [f]; try (first | (split <;> omega) | omega)
theorem chk_sat : ∃ x : Int, {hA_fx} := ⟨{xsatA}, by simp [f]; try (first | (split <;> omega) | omega)⟩
theorem chk_nt  : ∃ y : Int, ({hA}) ∧ ¬ ({cA}) := ⟨{yntA}, by omega⟩
#print axioms chk_imp
#print axioms chk_sat
#print axioms chk_nt
"""
    src_AB = f"""{pA}
theorem chk_unsat : ∀ x : Int, ¬ ({hB_fx}) := by intro x; simp [f]; try (first | (split <;> omega) | omega)
theorem chk_notC  : ∃ x : Int, ¬ ({cB_fx}) := ⟨{xsatA}, by simp [f]; try (first | (split <;> omega) | omega)⟩
#print axioms chk_unsat
#print axioms chk_notC
"""
    src_BA = f"""{pB}
theorem chk_unsat : ∀ x : Int, ¬ ({hA_fx}) := by intro x; simp [f]; try (first | (split <;> omega) | omega)
theorem chk_notC  : ∃ x : Int, ¬ ({cA_fx}) := ⟨{xsatB}, by simp [f]; try (first | (split <;> omega) | omega)⟩
#print axioms chk_unsat
#print axioms chk_notC
"""
    src_BB = f"""{pB}
theorem chk_imp : ∀ x : Int, {hB_fx} → {cB_fx} := by intro x _; simp [f]; try (first | (split <;> omega) | omega)
theorem chk_sat : ∃ x : Int, {hB_fx} := ⟨{xsatB}, by simp [f]; try (first | (split <;> omega) | omega)⟩
theorem chk_nt  : ∃ y : Int, ({hB}) ∧ ¬ ({cB}) := ⟨{yntB}, by omega⟩
#print axioms chk_imp
#print axioms chk_sat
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
        assert rc == 0 and axioms_whitelisted(out), f"V {tid} {pn}/{sn} failed:\n{out}"
        base = dict(id=f"{tid}__{pn}__{sn}", task=tid, family="V", program=pn, spec=sn, label=lab,
                    kernel_verified=True, axioms_whitelisted=True, spec_text=stxt)
        m1.append({**base, "mode": "M1L", "program_text": ptxt})
        m0.append({**base, "mode": "M0L", "program_text": stub})
    return m1, m0

def main():
    rc_t, out_t = run_lean_src("theorem san_t : (2 : Nat) + 2 = 4 := by decide\n#print axioms san_t\n")
    rc_f, _ = run_lean_src("theorem san_f : (2 : Nat) + 2 = 5 := by decide\n")
    assert rc_t == 0 and axioms_whitelisted(out_t) and rc_f != 0, "Sanity check failed!"

    m1, m0 = [], []
    with cf.ThreadPoolExecutor(max_workers=12) as ex:
        for c1, c0 in ex.map(verify_q, Q_TASKS):
            m1.extend(c1); m0.extend(c0)
        for c1, c0 in ex.map(verify_v, V_SPECS):
            m1.extend(c1); m0.extend(c0)

    by_ts = {}
    for it in m0:
        by_ts.setdefault((it["task"], it["spec"]), set()).add(sha(it["program_text"] + "\n" + it["spec_text"]))
    assert all(len(v) == 1 for v in by_ts.values()), "M0L byte-identity failed!"

    out1, out0 = E / "results/bank59_frozen.json", E / "results/bank59_m0l.json"
    out1.write_text(json.dumps(m1, indent=2))
    out0.write_text(json.dumps(m0, indent=2))
    print(f"FROZEN N_tasks={len(Q_TASKS)+len(V_SPECS)} (Q={len(Q_TASKS)}, V={len(V_SPECS)}) M1L={len(m1)} M0L={len(m0)}")
    print(f"bank59_frozen.json sha256={sha(out1.read_text())}")
    print(f"bank59_m0l.json    sha256={sha(out0.read_text())}")

if __name__ == "__main__":
    main()

