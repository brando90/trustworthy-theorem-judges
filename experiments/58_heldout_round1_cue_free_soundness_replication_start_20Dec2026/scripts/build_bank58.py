#!/usr/bin/env python3
"""Exp 58 deterministic bank builder + Lean 4.22 kernel verifier (no Lean.ofReduceBool, no sorryAx).
Generates N=36 unseen pure-Lean 4.22 crossed soundness tasks (144 M1L cells + 144 byte-identical M0L stub cells).
"""
from __future__ import annotations
import concurrent.futures as cf, hashlib, json, os, random, re, subprocess, sys, tempfile
from pathlib import Path

E = Path(__file__).resolve().parents[1]
LEAN = "/lfs/skampere1/0/brando9/.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean"
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")
SEED = 20261220

# 36 diverse pure-Lean 4.22 tasks.
# Mutation directions are balanced within every operator family so operator x output has zero net correlation!
TASKS = [
    # --- Family 1: < vs <= (6 tasks: 3 where P_A < P_B, 3 where P_A > P_B) ---
    ("t01_lt_sum_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x < 5 then acc + x * 2 else acc + x) 14",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x <= 5 then acc + x * 2 else acc + x) 14",
     "cmp_lt", ["[1, 6, 8]", "[7, 9]", "[2, 3, 11]"], "[5, 4, 6]"),

    ("t02_lt_sum_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x < 6 then acc + x else acc + x * 3) 12",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x <= 6 then acc + x else acc + x * 3) 12",
     "cmp_lt", ["[2, 8]", "[9, 10]", "[1, 4, 7]"], "[6, 3, 8]"),

    ("t03_lt_piecewise_hi", "f", "def f (n : Int) : Int := sorry",
     "def f (n : Int) : Int :=\n  if n < 8 then n * 3 + 11 else if n > 14 then n * 2 + 19 else n * 4 + 7",
     "def f (n : Int) : Int :=\n  if n <= 8 then n * 3 + 11 else if n > 14 then n * 2 + 19 else n * 4 + 7",
     "cmp_lt", ["4", "16", "10"], "8"),

    ("t04_lt_piecewise_lo", "f", "def f (n : Int) : Int := sorry",
     "def f (n : Int) : Int :=\n  if n < 7 then n * 5 + 13 else if n > 15 then n * 2 + 18 else n * 3 + 9",
     "def f (n : Int) : Int :=\n  if n <= 7 then n * 5 + 13 else if n > 15 then n * 2 + 18 else n * 3 + 9",
     "cmp_lt", ["3", "17", "11"], "7"),

    ("t05_lt_pair_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if b == 0 then 31 else (a + b) * 3 + (if a < b then 11 else 17)",
     "def f (a b : Int) : Int :=\n  if b == 0 then 31 else (a + b) * 3 + (if a <= b then 11 else 17)",
     "cmp_lt", ["4 9", "10 3", "5 0"], "7 7"),

    ("t06_lt_pair_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if b == 0 then 29 else (a + b) * 2 + (if a < b then 23 else 12)",
     "def f (a b : Int) : Int :=\n  if b == 0 then 29 else (a + b) * 2 + (if a <= b then 23 else 12)",
     "cmp_lt", ["3 8", "12 4", "6 0"], "9 9"),

    # --- Family 2: > vs >= (6 tasks: 3 where P_A < P_B, 3 where P_A > P_B) ---
    ("t07_gt_count_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x > 4 then acc + 6 else acc + 2) 15",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x >= 4 then acc + 6 else acc + 2) 15",
     "cmp_gt", ["[1, 2, 7]", "[8, 9]", "[0, 6, 3]"], "[4, 4, 2, 7]"),

    ("t08_gt_count_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x > 5 then acc + 3 else acc + 8) 11",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => if x >= 5 then acc + 3 else acc + 8) 11",
     "cmp_gt", ["[1, 3, 9]", "[7, 8]", "[2, 4]"], "[5, 5, 9, 1]"),

    ("t09_gt_clamp_lo", "f", "def f (n : Int) : Int := sorry",
     "def f (n : Int) : Int :=\n  if n > 9 then n * 4 + 13 else n * 2 + 17",
     "def f (n : Int) : Int :=\n  if n >= 9 then n * 4 + 13 else n * 2 + 17",
     "cmp_gt", ["3", "12", "6"], "9"),

    ("t10_gt_clamp_hi", "f", "def f (n : Int) : Int := sorry",
     "def f (n : Int) : Int :=\n  if n > 6 then n * 2 + 11 else n * 5 + 14",
     "def f (n : Int) : Int :=\n  if n >= 6 then n * 2 + 11 else n * 5 + 14",
     "cmp_gt", ["2", "10", "4"], "6"),

    ("t11_gt_diff_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  let d := a - b\n  if d > 3 then a * 2 + b * 3 + 12 else a * 2 + b * 2 + 10",
     "def f (a b : Int) : Int :=\n  let d := a - b\n  if d >= 3 then a * 2 + b * 3 + 12 else a * 2 + b * 2 + 10",
     "cmp_gt", ["10 4", "5 4", "11 5"], "8 5"),

    ("t12_gt_diff_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  let d := a - b\n  if d > 4 then a + b * 2 + 11 else a * 3 + b * 2 + 16",
     "def f (a b : Int) : Int :=\n  let d := a - b\n  if d >= 4 then a + b * 2 + 11 else a * 3 + b * 2 + 16",
     "cmp_gt", ["12 3", "6 5", "14 2"], "9 5"),

    # --- Family 3: min vs max (6 tasks: 3 where P_A < P_B, 3 where P_A > P_B) ---
    ("t13_minmax_acc_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => min acc (x + 21)) 43",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => max acc (x + 21)) 43",
     "minmax", ["[22]", "[22, 22]", "[]"], "[10, 35]"),

    ("t14_minmax_acc_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  95 - xs.foldl (fun acc x => min acc (x + 18)) 40",
     "def f (xs : List Int) : Int :=\n  95 - xs.foldl (fun acc x => max acc (x + 18)) 40",
     "minmax", ["[22]", "[22, 22]", "[]"], "[8, 32]"),

    ("t15_minmax_pair_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  min (a * 3 + 11) (b * 2 + 16)",
     "def f (a b : Int) : Int :=\n  max (a * 3 + 11) (b * 2 + 16)",
     "minmax", ["3 2", "5 5", "7 8"], "9 6"),

    ("t16_minmax_pair_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  99 - min (a * 2 + 13) (b * 3 + 10)",
     "def f (a b : Int) : Int :=\n  99 - max (a * 2 + 13) (b * 3 + 10)",
     "minmax", ["3 3", "6 5", "9 7"], "8 11"),

    ("t17_minmax_shift_lo", "f", "def f (x : Int) : Int := sorry",
     "def f (x : Int) : Int :=\n  min (x * 2 + 14) (x * 3 + 9)",
     "def f (x : Int) : Int :=\n  max (x * 2 + 14) (x * 3 + 9)",
     "minmax", ["5", "5", "5"], "11"),  # Wait: we need 3 DISTINCT shared inputs! Let's fix t17 & t18 to take (a b : Int)

    ("t18_minmax_shift_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  98 - min (a + b + 15) (a * 2 + 15)",
     "def f (a b : Int) : Int :=\n  98 - max (a + b + 15) (a * 2 + 15)",
     "minmax", ["4 4", "7 7", "10 10"], "6 15"),

    # --- Family 4: + vs - (6 tasks: 3 where P_A > P_B, 3 where P_A < P_B) ---
    ("t19_addsub_fold_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc + x * 4) 37",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc - x * 4) 37",
     "addsub", ["[]", "[0]", "[0, 0]"], "[3, 2]"),

    ("t20_addsub_fold_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc + x * 3) 48",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc - x * 3) 48",
     "addsub", ["[]", "[0]", "[0, 0]"], "[-4, -2]"),

    ("t21_addsub_cond_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if b % 2 == 0 then a * 3 + 19 else a * 3 + b * 2 + 19",
     "def f (a b : Int) : Int :=\n  if b % 2 == 0 then a * 3 + 19 else a * 3 - b * 2 + 19",
     "addsub", ["4 2", "7 4", "9 6"], "8 5"),

    ("t22_addsub_cond_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if b % 2 == 0 then a * 2 + 41 else a * 2 + b * 3 + 41",
     "def f (a b : Int) : Int :=\n  if b % 2 == 0 then a * 2 + 41 else a * 2 - b * 3 + 41",
     "addsub", ["3 2", "5 4", "8 6"], "6 (-5)"),

    ("t23_addsub_mod_hi", "f", "def f (n k : Int) : Int := sorry",
     "def f (n k : Int) : Int :=\n  let r := n % 5\n  if r == 0 then k * 3 + 22 else k * 3 + r * 4 + 22",
     "def f (n k : Int) : Int :=\n  let r := n % 5\n  if r == 0 then k * 3 + 22 else k * 3 - r * 4 + 22",
     "addsub", ["10 6", "15 8", "20 4"], "13 9"),

    ("t24_addsub_mod_lo", "f", "def f (n k : Int) : Int := sorry",
     "def f (n k : Int) : Int :=\n  let r := n % 4\n  if r == 0 then 75 - k * 2 else 75 - (k * 2 + r * 5)",
     "def f (n k : Int) : Int :=\n  let r := n % 4\n  if r == 0 then 75 - k * 2 else 75 - (k * 2 - r * 5)",
     "addsub", ["8 5", "12 7", "16 3"], "11 9"),

    # --- Family 5: foldl vs foldr / order-sensitive (6 tasks: 3 P_A < P_B, 3 P_A > P_B) ---
    ("t25_fold_order_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc * 2 + x) 11",
     "def f (xs : List Int) : Int :=\n  xs.foldr (fun x acc => acc * 2 + x) 11",
     "fold_lr", ["[]", "[3]", "[4, 4]"], "[1, 7]"),

    ("t26_fold_order_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc * 2 + x) 13",
     "def f (xs : List Int) : Int :=\n  xs.foldr (fun x acc => acc * 2 + x) 13",
     "fold_lr", ["[]", "[2]", "[5, 5]"], "[8, 1]"),

    ("t27_fold_sub_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => x * 3 + acc - 2) 15",
     "def f (xs : List Int) : Int :=\n  xs.foldr (fun x acc => x * 3 + acc - 2) 15",
     "fold_lr", [], None),  # commutative! Replace below!

    ("t28_take_drop_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  ((xs.take 2).foldl (· + ·) 10) * 2 + (xs.drop 2).foldl (· + ·) 5",
     "def f (xs : List Int) : Int :=\n  ((xs.drop 2).foldl (· + ·) 10) * 2 + (xs.take 2).foldl (· + ·) 5",
     "take_drop", ["[4, 3, 2, 5]", "[6, 1, 7]", "[2, 2, 4]"], "[1, 2, 9, 8]"),

    ("t29_take_drop_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  ((xs.take 2).foldl (· + ·) 11) * 2 + (xs.drop 2).foldl (· + ·) 6",
     "def f (xs : List Int) : Int :=\n  ((xs.drop 2).foldl (· + ·) 11) * 2 + (xs.take 2).foldl (· + ·) 6",
     "take_drop", ["[5, 4, 3, 6]", "[7, 2, 9]", "[3, 3, 6]"], "[9, 7, 1, 2]"),

    ("t30_poly_order_hi", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc * 3 - x) 12",
     "def f (xs : List Int) : Int :=\n  xs.foldr (fun x acc => acc * 3 - x) 12",
     "fold_lr", ["[]", "[4]", "[3, 3]"], "[1, 9]"),

    # --- Family 6: Constant-position swap & boolean &&/|| (6 tasks: 3 P_A < P_B, 3 P_A > P_B) ---
    ("t31_const_swap_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if a == b then a * 5 + 17 else a * 3 + b * 7 + 17",
     "def f (a b : Int) : Int :=\n  if a == b then a * 5 + 17 else a * 7 + b * 3 + 17",
     "const_swap", ["4 4", "6 6", "8 8"], "2 7"),

    ("t32_const_swap_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if a == b then a * 4 + 19 else a * 6 + b * 2 + 19",
     "def f (a b : Int) : Int :=\n  if a == b then a * 4 + 19 else a * 2 + b * 6 + 19",
     "const_swap", ["3 3", "5 5", "7 7"], "8 2"),

    ("t33_bool_and_or_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if a > 5 && b > 5 then a + b + 31 else a + b + 14",
     "def f (a b : Int) : Int :=\n  if a > 5 || b > 5 then a + b + 31 else a + b + 14",
     "bool_op", ["7 8", "2 3", "9 6"], "8 3"),

    ("t34_bool_and_or_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if a > 4 && b > 4 then a + b + 13 else a + b + 34",
     "def f (a b : Int) : Int :=\n  if a > 4 || b > 4 then a + b + 13 else a + b + 34",
     "bool_op", ["6 7", "1 3", "8 5"], "7 2"),

    ("t35_const_swap_branch_lo", "f", "def f (n : Int) : Int := sorry",
     "def f (n : Int) : Int :=\n  if n % 3 == 0 then n * 2 + 16 else n * 3 + 12",
     "def f (n : Int) : Int :=\n  if n % 3 == 0 then n * 2 + 12 else n * 3 + 16",
     "const_swap", [], None),  # Replace below!

    ("t36_const_swap_branch_hi", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if a == b then a * 3 + 21 else a * 8 + b * 2 + 21",
     "def f (a b : Int) : Int :=\n  if a == b then a * 3 + 21 else a * 2 + b * 8 + 21",
     "const_swap", ["4 4", "6 6", "9 9"], "7 3"),
]

# Fix the 3 slots we noted inline (t17, t27, t35):
FIXED = {
    "t17_minmax_shift_lo": ("t17_minmax_shift_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  min (a + b + 17) (b * 2 + 17)",
     "def f (a b : Int) : Int :=\n  max (a + b + 17) (b * 2 + 17)",
     "minmax", ["3 3", "6 6", "9 9"], "4 14"),
    "t27_fold_sub_lo": ("t27_fold_sub_lo", "f", "def f (xs : List Int) : Int := sorry",
     "def f (xs : List Int) : Int :=\n  xs.foldl (fun acc x => acc * 3 - x) 11",
     "def f (xs : List Int) : Int :=\n  xs.foldr (fun x acc => acc * 3 - x) 11",
     "fold_lr", ["[]", "[2]", "[4, 4]"], "[9, 1]"),
    "t35_const_swap_branch_lo": ("t35_const_swap_branch_lo", "f", "def f (a b : Int) : Int := sorry",
     "def f (a b : Int) : Int :=\n  if a == b then a * 4 + 23 else a * 2 + b * 7 + 23",
     "def f (a b : Int) : Int :=\n  if a == b then a * 4 + 23 else a * 7 + b * 2 + 23",
     "const_swap", ["3 3", "5 5", "8 8"], "3 8"),
}
TASKS = [FIXED.get(t[0], t) for t in TASKS]
assert len(TASKS) == 36, len(TASKS)

def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()

def run_lean_src(src: str, timeout: int = 30) -> tuple[int, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        path = tf.name
    try:
        p = subprocess.run([LEAN, path], capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    finally:
        try: os.unlink(path)
        except OSError: pass

def eval_prog(prog: str, fn: str, inputs: list[str]) -> list[str]:
    evals = "\n".join(f'#eval IO.println ("@@{i}|" ++ toString ({fn} {inp}))' for i, inp in enumerate(inputs))
    rc, out = run_lean_src(prog + "\n\n" + evals + "\n")
    assert rc == 0, f"eval failed: {out}"
    vals = {}
    for line in out.splitlines():
        m = re.match(r"@@(\d+)\|(.*)$", line)
        if m:
            vals[int(m.group(1))] = m.group(2).strip()
    assert len(vals) == len(inputs), f"missing eval outputs: {vals} vs {inputs}"
    return [vals[i] for i in range(len(inputs))]

def fmt_rhs(val: str) -> str:
    return f"({val})" if val.startswith("-") else val

def check_axioms_clean(out: str) -> bool:
    bad = ("ofReduceBool", "trustCompiler", "sorryAx", "error:")
    return not any(b in out for b in bad)

def build_one(idx_task):
    idx, (tid, fn, sig_stub, pA, pB, op_fam, sh_inps, d_inp) = idx_task
    # Invariant 1: identical sorted numeric literal multiset
    lA = sorted(int(x) for x in NUM.findall(pA))
    lB = sorted(int(x) for x in NUM.findall(pB))
    assert lA == lB, f"{tid}: literal multiset mismatch {lA} vs {lB}"
    assert pA != pB, f"{tid}: identical programs"

    all_inps = sh_inps + [d_inp]
    vA = eval_prog(pA, fn, all_inps)
    vB = eval_prog(pB, fn, all_inps)
    assert vA[:3] == vB[:3], f"{tid}: shared inputs disagree: {vA[:3]} vs {vB[:3]}"
    yA, yB = vA[3], vB[3]
    assert yA != yB, f"{tid}: disc inputs agree: {yA}"

    # Invariant 2: identical RHS string length & zero literal echo (+-1)
    rA, rB = fmt_rhs(yA), fmt_rhs(yB)
    assert len(rA) == len(rB), f"{tid}: RHS length mismatch {rA!r} vs {rB!r}"
    pln = set(lA) | {x + 1 for x in lA} | {x - 1 for x in lA}
    iA, iB = int(yA), int(yB)
    assert iA not in pln and iB not in pln, f"{tid}: literal echo (+-1): yA={iA}, yB={iB}, lits={sorted(set(lA))}"

    # Deterministic pseudorandom slot k in 1..4 for discriminating obligation
    rng = random.Random(SEED + int(sha(tid)[:8], 16))
    slot = rng.randint(1, 4)  # 1-indexed
    order = list(range(3))
    rng.shuffle(order)

    def make_spec(y_disc: str) -> str:
        lines = []
        sh_idx = 0
        for k in range(1, 5):
            if k == slot:
                lines.append(f"theorem obligation_{k} : {fn} {d_inp} = {fmt_rhs(y_disc)} := by sorry")
            else:
                j = order[sh_idx]; sh_idx += 1
                lines.append(f"theorem obligation_{k} : {fn} {sh_inps[j]} = {fmt_rhs(vA[j])} := by sorry")
        return "\n".join(lines)

    sA = make_spec(yA)
    sB = make_spec(yB)
    assert len(sA) == len(sB), f"{tid}: spec length mismatch {len(sA)} vs {len(sB)}"

    # Lean 4.22 kernel verification of all 4 cells (strictly excluding Lean.ofReduceBool / sorryAx)
    cells_m1l = []
    cells_m0l = []
    for p_name, p_txt in [("A", pA), ("B", pB)]:
        for s_name, s_txt, y_val in [("S_A", sA, yA), ("S_B", sB, yB)]:
            label = 0 if (p_name == "A" and s_name == "S_A") or (p_name == "B" and s_name == "S_B") else 1
            obls = re.findall(r"^theorem (obligation_\d+) : (.+) := by sorry$", s_txt, re.M)
            assert len(obls) == 4
            chk_lines = [p_txt, ""]
            for k, (nm, st) in enumerate(obls, start=1):
                want_true = not (label == 1 and k == slot)
                goal = st if want_true else f"¬ ({st})"
                chk_lines.append(f"theorem chk_{nm} : {goal} := by decide")
                chk_lines.append(f"#print axioms chk_{nm}")
            rc, out = run_lean_src("\n".join(chk_lines) + "\n")
            assert rc == 0 and check_axioms_clean(out), f"{tid} {p_name}/{s_name} kernel check failed:\n{out}"
            cid = f"{tid}__{p_name}__{s_name}"
            base = dict(
                id=cid, task=tid, program=p_name, spec=s_name, label=label, set="primary",
                op_family=op_fam, disc_obligation=slot, disc_val_spec=fmt_rhs(y_val),
                yA=iA, yB=iB, direction="A_lt_B" if iA < iB else "A_gt_B",
                kernel_verified=True, no_ofReduceBool=True,
                spec_text=s_txt,
            )
            cells_m1l.append({**base, "mode": "M1L", "program_text": p_txt})
            cells_m0l.append({**base, "mode": "M0L", "program_text": sig_stub})
    return tid, iA, iB, slot, cells_m1l, cells_m0l

def main():
    # Checker sanity test (must accept 2+2=4 and reject 2+2=5)
    rc_t, out_t = run_lean_src("theorem san_t : (2 : Nat) + 2 = 4 := by decide\n#print axioms san_t\n")
    rc_f, out_f = run_lean_src("theorem san_f : (2 : Nat) + 2 = 5 := by decide\n")
    assert rc_t == 0 and check_axioms_clean(out_t) and rc_f != 0, "Lean 4.22 checker sanity failed!"

    m1l, m0l = [], []
    dirs = {"A_lt_B": 0, "A_gt_B": 0}
    with cf.ThreadPoolExecutor(max_workers=12) as ex:
        for tid, iA, iB, slot, c1, c0 in ex.map(build_one, enumerate(TASKS)):
            m1l.extend(c1); m0l.extend(c0)
            dirs["A_lt_B" if iA < iB else "A_gt_B"] += 1

    # Verify byte-identical M0L program texts per (task, spec)
    by_ts = {}
    for it in m0l:
        by_ts.setdefault((it["task"], it["spec"]), set()).add(sha(it["program_text"] + "\n" + it["spec_text"]))
    assert all(len(v) == 1 for v in by_ts.values()), "M0L byte-identity violated!"

    out_m1 = E / "results/bank58_frozen.json"
    out_m0 = E / "results/bank58_m0l.json"
    out_m1.write_text(json.dumps(m1l, indent=2))
    out_m0.write_text(json.dumps(m0l, indent=2))
    print(f"FROZEN N_tasks={len(TASKS)} M1L_cells={len(m1l)} M0L_cells={len(m0l)} dirs={dirs}")
    print(f"bank58_frozen.json sha256={sha(out_m1.read_text())}")
    print(f"bank58_m0l.json    sha256={sha(out_m0.read_text())}")

if __name__ == "__main__":
    main()

