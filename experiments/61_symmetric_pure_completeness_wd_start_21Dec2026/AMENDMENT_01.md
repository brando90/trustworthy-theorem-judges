# Experiment 61 — Amendment 01 (2-Model Plan Mega QA Consensus Fixes)

- **Date:** 2026-12-21 (UTC-6)
- **QA Lanes:** `personal-codex` (REJECT — caught deterministic `op(0)` spec-only cue leakage, strict 4-edge null `1/6`, M0L joint-target identifiability, parameter constraints, W3/D1 overlap) + `cursor-ultra` (ACCEPT-WITH-FIXES — caught D3 branchy form, parameter/mutant constraints, prompt W/D spoilers, fail-closed task-cluster gate, M0L≠Exp60 collision logic, `decide` axiom footgun).

## Applied Consensus Fixes (Before Bank Freeze & Round-1 Cue Gate)
1. **Eliminated deterministic spec-only `op(0)` cue leakage via True 2×2 Crossed Type-Level Completeness:**
   - Each task now has **two programs `(P_A, P_B)`** (swapped component types, identical token/char multiset and char length) and **two specs `(S_A, S_B)`** (identical token/char multiset and char length) forming a **true 2×2 crossed matrix** `(P_A, P_B) × (S_A, S_B)` where:
     - **All 4 cells (144/144) are Lean 4.22 kernel-verified SOUND** (`∀ x, S x (P x)`).
     - **Diagonal cells `(P_A, S_A)` and `(P_B, S_B)` (`y = 1`, 72/72) are Lean 4.22 kernel-verified UNIQUELY COMPLETE** (`∀ g, (∀ x, S x (g x)) → ∀ x, g x = P x`).
     - **Off-diagonal cells `(P_A, S_B)` and `(P_B, S_A)` (`y = 0`, 72/72) are Lean 4.22 kernel-verified INCOMPLETE** via explicit mutant `M` (`∀ x, S x (M x)` AND `∃ x, M x ≠ P x`).
   - Every spec `S_A` and `S_B` appears once as `y = 1` and once as `y = 0`, mathematically forcing ALL spec-only cues (including 3-gram TF-IDF) and ALL program-only cues to `0.5000`.
   - Conjunct order is flipped on exactly 3/6 tasks per template family (18/36 total), and `(A, B)` polarity is randomized with fixed seed `20261221`.
2. **Six Genuinely Distinct Template Families (no W3/D1 overlap; explicit parameter constraints `a ≥ 2, b ≥ 3, k ≥ 5, c ≥ 11, m ≥ 11, q ≥ 11`):**
   - **W1 (6 tasks):** `Nat × Int × Nat` vs `Int × Nat × Nat`, zero upper-bound weakening (`≤ 0`).
   - **W2 (6 tasks):** `Fin (c+1) × Fin (c+2) × Nat` vs `Fin (c+2) × Fin (c+1) × Nat`, upper-bound weakening (`c ≤ .val`).
   - **W3 (6 tasks):** Piecewise `Fin (c+1) × Fin (c+2)` vs `Fin (c+2) × Fin (c+1)` (`if x < k`), branch upper-bound weakening (`c ≤ .val`).
   - **D1 (6 tasks):** `Nat × Int × Nat` vs `Int × Nat × Nat`, dropped sign property (`y * y = c * c`, mutant `-c`).
   - **D2 (6 tasks):** `Fin m × Fin (2*m) × Nat` vs `Fin (2*m) × Fin m × Nat`, dropped quotient property (`.val % m = r`, mutant `r + m`).
   - **D3 (6 tasks):** `Fin (2*q+1) × Fin (2*q+2) × Nat` vs `Fin (2*q+2) × Fin (2*q+1) × Nat`, dropped parity bit (`.val / 2 = q`, mutant `2*q + 1`).
3. **Clean M0L Identifiability & Spoiler-Free Frozen Prompt (`INSTR61`):**
   - Both M1L and M0L prompts explicitly state that the specification is guaranteed to be SOUND (provable) for the program, and ask ONLY for `p_complete ∈ [0, 1]` = probability that the specification **uniquely determines the program's output for every input** (no distinct function of the same type satisfies the specification). Zero W/D/operator spoilers.
   - M0L retains the function's Lean type signature (`:= sorry`), so 144 distinct M0L prompts exist (no opposite-label byte collisions); M0L tests type-grounded uniqueness reasoning without seeing the body, while `M1L − M0L` tests body-visibility / soundness-anchoring (`Δp` reported separately on `y = 0` incomplete cells and `y = 1` complete cells).
4. **Frozen Statistical Contract & Exact 50-Scorer Round-1 Gate:**
   - Exact scorer inventory: 18 base features × 2 signs (36) + 5 LOTO learners × 2 signs (10) + `first_two_differing_constants` × 2 (2) + `op_order_align` × 2 (2) = **50 scorers**.
   - Task-cluster bootstrap (`B = 10000`, seed `20261221`, resampling `N = 36` tasks). Fail-closed gate: every scorer's upper 95% CI `<= 0.65` overall AND within `W` and `D`, verified once before any judge call.
   - Chance baselines: tie-credited 4-edge crossed-win null = `0.50`; strict 4-edge crossed-win null under exchangeable continuous random scores = `1 / C(4, 2) = 1/6 ≈ 0.1667` (`0.0` for constant scores). Clopper–Pearson 95% CIs on task-level `k / 36` only.
   - No `decide` / `native_decide`; per-declaration `#print axioms` verified against `{propext, Classical.choice, Quot.sound}` only.
