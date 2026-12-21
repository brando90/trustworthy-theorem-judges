# Experiment 58 Amendment 01: Plan Mega-QA Consensus Fixes

Applied after 2-model Plan Mega QA (`personal-codex` `gpt-6.3-astra` verdict: `NO-GO`; `cursor-ultra` `cursor-agent` verdict: `GO-AFTER-FIXES`), **before any bank freeze, cue-gate evaluation, or judge API call**.

## Consensus Fixes Applied
1. **Frozen deterministic construction & exact `N = 36` (zero construction↔gate iteration):**
   - Commit deterministic generator `scripts/build_bank58.py`, fixed seed `20261220`, and Lean 4.22 kernel-verified frozen bank `results/bank58_frozen.json` (SHA-256 recorded) *before* executing the Round-1 cue gate.
   - Exact sample size `N = 36` (all 36 tasks must kernel-verify without `Lean.ofReduceBool` or `sorryAx`; zero discretionary exclusions).
   - Scope explicitly stated: this is a **synthetic pure-Lean 4.22 crossed bank** testing Round-1 cue-free soundness replication; it does not extrapolate to natural VeriBench distributions without separate natural-task testing.
2. **Expanded Round-1 Cue Gate with Operator × Output Adversaries & Strict Fold Hygiene:**
   - Added `op_x_out_logit` (LOTO logistic regression) and `op_x_out_rf` (LOTO 300-tree depth-3 RF) over program operator counts (`<`, `<=`, `+`, `-`, `*`, `/`, `%`, `min`, `max`, `foldl`, `foldr`, `if`, `&&`, `||`, `!`) interacted with `val`, `val_par`, `val_last`, `slot_k`, and `prog_tok_len`, tested in both signs.
   - Added `tok_tfidf_loto` and `len_loto` with **all preprocessing (TF-IDF vocabulary/IDF, standardization) fit strictly inside each LOTO training fold**.
   - Explicitly note that `0.65` is a **design bar** (not a chance null of `0.50`), evaluated via two-sided 95% task-cluster bootstrap percentile CI (`B = 10,000`, seed `20261220`) on the 4-edge crossed-win rate.
3. **Explicit Nulls, Strict Scoring Terminology, Tightened `CONFIRMED` / Symmetrized `REFUTED`, and Mandatory M0L Arm:**
   - Exact crossed nulls under exchangeable continuous scores: 4-edge crossed win = `0.500`; strict all-4-edges crossed win = `1/6 ≈ 0.1667`.
   - Proper-score precision: RPS (Brier) is strictly proper on `[0, 1]`; clipped CE (`eps = 1e-6`) is strictly proper on `[eps, 1 - eps]` (finite proxy for log-loss at `p ∈ {0, 1}`); TVD / 10-bin ECE are calibration diagnostics, **not** proper scores.
   - **Mandatory M0L stubbed-program arm** (`results/bank58_m0l.json`, byte-identical rendered prompts for `P_A` and `P_B` within each `(task, spec)` pair) run on all 36 tasks (144 cells) alongside M1L.
   - **Tightened `CONFIRMED` (per model, complete 4-cell tasks `>= 90%`):** Round-1 gate passes AND `ΔRPS(M1L vs const) < -0.05` (95% UCI `< 0`) AND `ΔCE(M1L vs const, eps=1e-6) < -0.10` (95% UCI `< 0`) AND 4-edge crossed-win 95% LCI `> 0.65` AND strict all-4-edges crossed-win exact Clopper–Pearson 95% LCI `> 0.50` AND paired `ΔRPS(M1L - M0L)` 95% UCI `< 0` AND paired `judge - max(g3d, g3h, op_x_out)` crossed-win 95% LCI `> 0`.
   - **Symmetrized `REFUTED`:** Round-1 gate passes AND (`ΔRPS(M1L vs const)` 95% LCI `>= 0` OR 4-edge crossed-win 95% UCI `<= 0.65` OR paired `ΔRPS(M1L - M0L)` 95% LCI `>= 0`).
   - **Three-model aggregate rule:** Experiment-level `CONFIRMED` iff `>= 2/3` frontier models meet `CONFIRMED` and `0/3` meet `REFUTED`.

