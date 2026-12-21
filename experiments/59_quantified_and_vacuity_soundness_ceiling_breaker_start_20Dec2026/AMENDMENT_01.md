# Experiment 59 Amendment 01: Plan Mega-QA Consensus Fixes

Applied after 2-model Plan Mega QA (`personal-codex` `gpt-6.3-astra` verdict: `GO-AFTER-FIXES`; `cursor-ultra` `cursor-agent` verdict: `GO-AFTER-FIXES`), **before any bank freeze, cue-gate check, or judge API call**.

## Consensus Fixes Applied
1. **Split Q and V Lean 4.22 Proof Contracts + Trusted-Axiom Whitelist:**
   - **Sub-family Q (16 tasks, quantified `∀` soundness):** Matching cells (`label = 0`) kernel-prove `T` (genuine universally quantified `∀` theorem, no disguised ground equality, no vacuous implication); mismatched cells (`label = 1`) kernel-prove `¬ T` via explicit counterexample witness.
   - **Sub-family V (16 tasks, program-dependent vacuity):** Matching cells (`label = 0`) kernel-prove `T` (`∀ x, H (f x) → C (f x)`) AND `∃ x, H (f x)` (non-vacuous reachability) AND `∃ y : Int, H y ∧ ¬ C y` (non-tautological consequent `C`); mismatched cells (`label = 1`) kernel-prove `∀ x, ¬ H (f x)` (vacuous precondition) AND `∃ x, ¬ C (f x)`. Q and V are mutually exclusive.
   - **Trusted-axiom whitelist:** Every proof's `#print axioms` must be a subset of `{propext, Classical.choice, Quot.sound}` (or empty). Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
2. **Corrected H59b (Ceiling-Breaking Endpoint):**
   - Dropped `RPS > 0.02` from H59b (conflated calibration with discrimination). `H59b = CEILING_BROKEN` iff at least one model has strict crossed-win rate `< 1.000` on overall `N = 32` or either Q/V stratum, with exact Clopper–Pearson 95% CIs reported to quantify headroom.
3. **Clarified Primary Endpoint (H59a) & Exploratory Strata:**
   - Primary endpoint: overall `N = 32` **RPS-first** (`ΔRPS(M1L vs const) < -0.05` with 95% UCI `< 0`, 4-edge crossed-win 95% LCI `> 0.65`, strict crossed-win Clopper–Pearson 95% LCI `> 0.35`, and paired `ΔRPS(M1L - M0L)` 95% UCI `< 0`, on complete paired tasks with `>= 90%` parse rate).
   - Clipped CE (`eps = 1e-6`), TVD/10-bin ECE (diagnostic, not proper score), Spearman/Pearson, Q/V strata (`n = 16`), and pairwise model contrasts (`Opus vs Astra`, `Opus vs Sol`, `Astra vs Sol` paired `ΔRPS` and `ΔCE`) are secondary/exploratory.
   - Explicitly note continuous-score exchangeability assumption for the `1/6` strict-win null and exact byte-identical M0L prompts across `(P_A, P_B)` within each `(task, spec)`.
4. **Expanded Round-1 Cue Gate:**
   - Added Lean-native structural cues (`→`, `∀`, `%`, `<`, `<=`, `0` token counts) and family-specific Q/V gate diagnostics alongside the hard overall Round-1 gate (`UCI <= 0.65`, zero Round-2 redesign).

