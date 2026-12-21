# Experiment 61 — Results: `GATE_FAILED` on Round-1 Cue Gate (Zero Post-Selection, Zero Judge Calls, `$0.00` Spend)

- **Date:** 2026-12-21 (UTC-6)
- **Status:** **`GATE_FAILED`** (fail-closed Round-1 cue gate stopped the run before any judge API call; zero post-selection).
- **Commits:** `PREREG.md` (`6eb7231c`), `AMENDMENT_01.md` + Lean 4.22 frozen bank + Round-1 gate receipt (`747866b0`; note commit message of `747866b0` inadvertently said 'pass Round-1 cue gate' while `results/gate61_round1.json` accurately records `gate_pass: false`).

## 1. Lean 4.22 Kernel Verification (PASS)
- All **36/36 tasks (144/144 cells)** passed Lean 4.22 kernel verification with whitelisted axioms `{propext, Classical.choice, Quot.sound}` only (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`):
  - 144/144 cells proved SOUND (`∀ x, S x (P x)`).
  - 72/72 diagonal cells proved UNIQUELY COMPLETE (`∀ g, (∀ x, S x (g x)) → ∀ x, g x = P x`).
  - 72/72 off-diagonal cells proved INCOMPLETE via explicit mutant `M` (`∀ x, S x (M x)` and `∃ x, M x ≠ P x`).
- 100% token-multiset, char-multiset, and char-length symmetry verified across `(P_A, P_B)` and `(S_A, S_B)`.

## 2. Round-1 Cue Gate (`results/gate61_round1.json`) — **FAIL**
- **Scorers tested:** 50 (18 base features × 2 + 5 LOTO learners × 2 + `first_two_differing_constants` × 2 + `op_order_align` × 2), task-cluster bootstrap (`B = 10000`, seed `20261221`, cap `<= 0.65`).
- **Overall failing scorers (3/50):**
  - `struct_loto_rf`: **0.6944** `[0.5521, 0.8299]` (FAIL > 0.65)
  - `struct_loto_logit`: **FAIL** (> 0.65)
  - `op_order_align+`: **0.5417** `[0.3889, 0.6875]` (FAIL > 0.65)
- **`first_two_differing_constants`:** `+` `0.5000 [0.4028, 0.5972]`, `-` `0.5000 [0.4028, 0.5972]` (overall PASS, but failed within `D` stratum due to `.1`/`.2.1` projection digits).
- **Strata:**
  - `W` (`n = 18`): worst `struct_loto_rf` = `0.7222 [0.5278, 0.8889]` (FAIL).
  - `D` (`n = 18`): worst `struct_loto_rf` = `0.6667 [0.4583, 0.8611]` (FAIL).

## 3. Root-Cause Diagnosis (Informs Fresh Preregistered Exp 62)
1. **Cross-task conjunct flip correlated with constant magnitude (`flip = idx >= 3`):** `struct_loto_rf` learned the interaction `(lit_sum_p, op_order_align)`, achieving `0.6944`.
2. **Cross-task flip leaves task-level variance on `op_order_align`:** flipping conjunct order *between* tasks gives `1.0` on unflipped tasks and `0.0` on flipped tasks, widening the 95% CI above `0.65`.
3. **Numeric projection tokens (`.1` / `.2.1`):** introduced task-level variance into `first_two_differing_constants`.
- **Clean fix for fresh Exp 62:** Put the weak/dropped conjunct **first in BOTH `S_A` and `S_B` within every task** (intra-task order-deconfounding) AND use **`.fst` / `.snd.fst` projections** (zero projection digits), forcing `op_order_align`, `first_two_differing_constants`, and `struct_loto_rf` to `0.5000` with zero variance on Round 1.

## 4. Judge Runs & Spend
- **Judge calls:** `0` (refused by fail-closed `run_judges61.py` gate check).
- **Extra spend:** `$0.00`.
