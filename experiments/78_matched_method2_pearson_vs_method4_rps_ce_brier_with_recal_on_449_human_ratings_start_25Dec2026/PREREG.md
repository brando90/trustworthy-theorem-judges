# Experiment 78 Pre-Registration — Matched Method 2 (Pearson, Raw & Leak-Free Recalibrated) vs Method 4 (RPS, CE, Brier) on 449 Real Human Ratings (Diagnostic)

- **Date:** 12-25-2026 (America/Chicago)
- **Spend:** `$0.00` (`0` new LLM calls; 100% deterministic CPU Python over frozen Experiment 28/50 H4 forecasts and 449 real expert human ratings).
- **Scope:** Strictly **diagnostic** on the already-opened 50-task `DEV_HISTORY_449` panel (`175` artifacts, `449` ratings; `25` old tasks / `75` artifacts + `25` new tasks / `100` artifacts). Not a sealed Wave-2 confirmation.
- **Motivation (`AGENTS.md` 11-09-2026 priority + Sanmi Koyejo pushback):** Compare Method 2 (correlation training, starting with Pearson) against Method 4 (proper-loss training: normalized ranked probability score [RPS] primary, with cross-entropy [CE] and multiclass Brier as separate conditions) under **matched capacity, features, splits, and validation-RPS hyperparameter selection**—explicitly giving Pearson its strongest fair defense (`M2_pearson_recal`: leak-free in-fold ordinal recalibration on top of Pearson-learned weights).

## 1. Anchors & Inputs
- Loaded via `run_exp72.load_exp50()` with exact `< 1e-12` assertions against `experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/results/analysis50_stageA.json`:
  - `set_aware_const` Rating RPS `= 0.11861218`
  - `human_shrunk_lam01` (LORO shrunk `λ = 0.1` toward `set_aware_const`) Rating RPS `= 0.08158876`
  - `human_unshrunk` (`λ = 0.0`) Rating RPS `= 0.08756410`

## 2. Two Matched Model Families (Identical Capacity, Features & Validation-RPS Grid)
Hyperparameter grid: `λ ∈ {0.0, 0.01, 0.1, 1.0, 10.0}` selected strictly by **inner-fold validation Rating RPS** for every method.

### Family A — 3-Company Simplex Mixture + 2-Parameter Monotonic Ordinal Cumulative-Logit Head (`A_argon`, `A_opus`, `A_astra`)
1. `A_M2_pearson_raw`: maximizes training Pearson correlation between mixture mean `μ(w)` and human mean `r̄_i` (with `L2` penalty toward uniform weights `1/3`), outputs `P_mix(w*)` directly.
2. `A_M2_pearson_recal`: learns `w*` strictly by maximizing training Pearson correlation, then fits a leak-free in-fold 2-parameter monotonic ordinal cumulative-logit map `(a, b)` minimizing training RPS on top of `P_mix(w*)`.
3. `A_M4_rps` (**primary**): jointly minimizes training normalized Rating RPS over `(w, a, b)`.
4. `A_M4_ce`: jointly minimizes training cross-entropy (CE) over `(w, a, b)`.
5. `A_M4_brier`: jointly minimizes training multiclass Brier score over `(w, a, b)`.

### Family B — Regularized 6-Feature Ordinal Cumulative-Logit Model (`[mean_argon, mean_opus, mean_astra, std_argon, std_opus, std_astra]`)
1. `B_M2_pearson_raw`: maximizes training Pearson correlation of `s = x^T β` (ridge penalty `λ ||β||^2`), mapped to 6 bins via fixed uncalibrated temperature-1 Gaussian kernel centered at `s_scaled`.
2. `B_M2_pearson_recal`: learns `β*` strictly by maximizing training Pearson correlation, then fits a leak-free in-fold 5-threshold cumulative-logit ordinal head `(a, c_0 < ... < c_4)` minimizing training RPS on the frozen scalar score `s = x^T β*`.
3. `B_M4_rps` (**primary**): directly minimizes training normalized Rating RPS over `(β, c_0, ..., c_4)`.
4. `B_M4_ce`: directly minimizes training CE over `(β, c_0, ..., c_4)`.
5. `B_M4_brier`: directly minimizes training multiclass Brier score over `(β, c_0, ..., c_4)`.

## 3. Evaluation Protocols & Hypotheses
1. **50-Fold Nested LOTO** (outer 49/1 task split; inner 5-fold task-disjoint validation RPS selection): Rating RPS (pooled, old, new), Emp-H RPS, exact Gneiting–Resin (2023) PAV Murphy `UNC / DSC / MCB` (assert residual `< 1e-12`), CE, TVD, Spearman, Pearson, and `B = 10,000` artifact-weighted task-cluster bootstrap 95% CIs (Percentile, BCa, Bayesian Dirichlet; fixed-forecast bootstrap disclosed).
2. **500 Stratified Task-Disjoint Splits** (`25` train / `10` val / `15` test tasks, stratified across old/new cohorts, seed `2026122578`): win rate and mean/95% inter-split intervals of paired `ΔRPS`, `ΔCE`, `ΔTVD`, `ΔDSC`, `ΔMCB`, and `ΔSpearman`.
- **H78a:** `M4_rps` beats `M2_pearson_raw` on held-out Rating RPS and CE in both families.
- **H78b (Decisive Sanmi Test):** Compare `M4_rps` vs `M2_pearson_recal` (Pearson + leak-free in-fold ordinal recalibration) on held-out Rating RPS, CE, and Murphy `DSC` / `MCB`; report honestly whether direct proper-loss training retains a statistically significant edge or whether leak-free post-hoc ordinal recalibration closes the gap.
