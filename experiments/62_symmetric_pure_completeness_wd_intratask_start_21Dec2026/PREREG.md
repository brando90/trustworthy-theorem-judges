# Experiment 62 — Pre-Registration: Intra-Task Order-Deconfounded Symmetric Pure Completeness Bank (`W` Weakened + `D` Dropped-Property)

- **Date:** 2026-12-21 (UTC-6)
- **Repo:** `brando90/trustworthy-theorem-judges`
- **Directory:** `experiments/62_symmetric_pure_completeness_wd_intratask_start_21Dec2026/`
- **Compute:** SNAP `skampere1` CPU only (Lean 4.22 kernel verification + Round-1 50-scorer cue gate + analysis); Stanford AI API gateway (`$0.00` extra spend).

## 1. Motivation & Lesson from Exp 61 (`GATE_FAILED`)
Exp 61 verified 144/144 Lean 4.22 cells (all 144 sound, 72 uniquely complete, 72 mutant-witnessed incomplete) but honestly stopped at `GATE_FAILED` on Round 1 (`struct_loto_rf = 0.6944`, `op_order_align+ = 0.5417 [0.3889, 0.6875]`, zero judge calls) because cross-task conjunct flipping (`flip = idx >= 3`) correlated with constant magnitude and left task-level variance on `op_order_align` and `.1`/`.2.1` projection digits.

**Exp 62** applies two clean structural deconfounders **within every single task**:
1. **Intra-task weak-operator slot alignment:** Both `S_A` and `S_B` place the non-exact (`≤`, `^ 2`, `%`, `/`) conjunct in the **exact same slot** (1st conjunct) within every task, so `op_order_align` has zero within-task contrast between `S_A` and `S_B`.
2. **Digit-free projections (`.fst`, `.snd.fst`, `.snd.snd`):** Eliminates `.1`/`.2` numeric tokens from projections so `S_A` and `S_B` share the exact same numeric constant sequence.

## 2. True 2×2 Crossed All-Sound Pure-Completeness Design (`N = 36` Tasks, 144 M1L + 144 M0L Cells)
Each task has two programs `(P_A, P_B)` (swapped component types, 100% identical token/char multiset and char length) and two specs `(S_A, S_B)` (100% identical token/char multiset and char length):
- **All 144/144 cells Lean 4.22 kernel-verified SOUND** (`∀ x, S x (P x)`).
- **72/72 diagonal cells `(P_A, S_A)` and `(P_B, S_B)` (`y = 1`) Lean 4.22 kernel-verified UNIQUELY COMPLETE** (`∀ g, (∀ x, S x (g x)) → ∀ x, g x = P x`).
- **72/72 off-diagonal cells `(P_A, S_B)` and `(P_B, S_A)` (`y = 0`) Lean 4.22 kernel-verified INCOMPLETE** via explicit mutant `M` (`∀ x, S x (M x)` AND `∃ x, M x ≠ P x`).
- Trusted-axiom whitelist: `{propext, Classical.choice, Quot.sound}` ONLY; per-declaration `#print axioms`; strictly NO `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `decide`/`native_decide`.

### Six Distinct Template Families (6 tasks each, `a ≥ 2, b ≥ 11, c ≥ 11, k ≥ 11, m ≥ 11, q ≥ 11`):
- **W1 (6 tasks):** `Nat × Int × Nat` vs `Int × Nat × Nat`, zero upper-bound weakening (`≤ 0`).
- **W2 (6 tasks):** `Fin (c+1) × Fin (c+2) × Nat` vs `Fin (c+2) × Fin (c+1) × Nat`, upper-bound weakening (`c ≤ .val`).
- **W3 (6 tasks):** Piecewise `Fin (c+1) × Fin (c+2)` vs `Fin (c+2) × Fin (c+1)` (`if x < k`), branch upper-bound weakening (`c ≤ .val`).
- **D1 (6 tasks):** `Nat × Int × Nat` vs `Int × Nat × Nat`, dropped sign property (`^ 2 = c ^ 2`, mutant `-c`).
- **D2 (6 tasks):** `Fin m × Fin (2*m) × Nat` vs `Fin (2*m) × Fin m × Nat`, dropped quotient property (`.val % m = r`, mutant `r + m`).
- **D3 (6 tasks):** `Fin (2*q+1) × Fin (2*q+2) × Nat` vs `Fin (2*q+2) × Fin (2*q+1) × Nat`, dropped parity bit (`.val / 2 = q`, mutant `2*q + 1`).

## 3. Fail-Closed Round-1 Cue Gate (50 Scorers, Zero Post-Selection)
- Exact 50-scorer inventory: 18 base features × 2 signs (36) + 5 LOTO learners × 2 signs (10) + `first_two_differing_constants` × 2 (2) + `op_order_align` × 2 (2) = **50 scorers**.
- Task-cluster bootstrap (`B = 10000`, seed `20261221`). Fail-closed cap: every scorer's upper 95% CI `<= 0.65` overall AND within `W` and `D`, checked once before any judge call. Runner verifies `gate_pass == True` and `bank_sha256` match.

## 4. Prompt, Arms, Hypotheses, & Mandatory Metrics Order
- **Judges (Stanford AI API gateway, `$0.00` extra spend):** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol`.
- **Frozen spoiler-free prompt (`INSTR62`):** Guarantees soundness in both M1L and M0L; asks ONLY for `p_complete ∈ [0, 1]` = probability that the specification uniquely determines the function's output for every input (no distinct function of the same Lean type satisfies the specification). Zero W/D/operator hints.
- **Arms:** `M1L` (144 cells, full program) and `M0L` (144 distinct cells, stubbed body `:= sorry` retaining Lean type signature). M0L tests type-grounded uniqueness reasoning; `M1L − M0L` tests body-visibility / soundness-anchoring (`Δp` reported separately on `y = 0` incomplete cells and `y = 1` complete cells).
- **Hypotheses & Chance Nulls:**
  - **H1:** Frontier judges beat chance on pure completeness: task-bootstrap upper 95% CI of `RPS < 0.25`, `clipped CE < ln 2 ≈ 0.6931`, tie-credited crossed-win lower 95% CI `> 0.50` (null `0.50`), strict 4-edge crossed-win Clopper–Pearson lower 95% CI `> 1/6 ≈ 0.1667` (exchangeable continuous null `1/C(4,2) = 1/6`).
  - **H2:** Paired task-level `M1L − M0L` on RPS, clipped CE, crossed-win, and `Δp(y=0)` (positive `Δp(y=0)` = soundness-anchoring bias from seeing the sound body).
- **Mandatory metrics order:** (1) **RPS** and **clipped CE (`eps = 1e-6`)** FIRST; (2) **10-bin ECE** (explicitly labeled); (3) **strict 4-edge crossed-win** (exact Clopper–Pearson 95% CI on `k/36`) + **tie-credited 4-edge crossed-win**; (4) **AUROC**, **Spearman ρ**, **Pearson r**; (5) paired `M1L − M0L` (including `Δp(y=0)`), `W` vs `D` strata, and pairwise model contrasts.
