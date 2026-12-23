# Experiment 77 — Pre-Registration: Leak-Free LOTO Murphy Miscalibration (MCB) Recalibration on Experiment 50 Real Expert Human Ratings

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/77_loto_mcb_recalibration_on_exp50_human_ratings_start_23Dec2026/`
- **Spend & Compute:** `$0.00` (`0` new LLM calls; 100% deterministic CPU Python over committed Exp 50 inputs: 449 real expert ratings, 175 artifacts, 50 tasks).
- **Status / Scope Disclosure:** Explicitly **diagnostic on the opened 50-task `DEV_HISTORY_449` panel** (not a sealed Wave-2 confirmation).

## 1. Scientific Motivation
- Experiment 72's exact Gneiting–Resin (2023) Murphy PAV decomposition showed that `25.3%–44.4%` of frontier judges' empirical-distribution RPS on Experiment 50's 449 real human expert ratings is pure miscalibration (`MCB`: `0.0319` Astra, `0.0135` Argon, `0.0123` Opus, `0.0148` Ensemble), and raw zero-fit `A_ensemble` missed the pre-registered `+0.01` held-out human non-inferiority upper bound by only `0.0050` (`-0.0036 [-0.0208, +0.0150]`).
- Here we test **strictly leak-free leave-one-task-out (LOTO) post-processing** (every parameter fitted exclusively on the 49 training tasks, evaluated on the held-out 50th task) across:
  1. `raw`: zero-fit H4 forecasts.
  2. `loto_temp`: 1-parameter LOTO temperature scaling (`p_k ∝ (p_k + eps)^{1/T}`) minimizing training RPS.
  3. `loto_ord_shift`: 2-parameter LOTO ordinal cumulative-logit recalibration (`logit(P(R <= c)) = a * logit(Q_c) + b`) minimizing training RPS.
  4. `loto_simplex_ens`: 3-company simplex-weighted + ordinal-recalibrated ensemble fitted strictly on the 49 training tasks minimizing training RPS.
- We report exact Murphy `MCB`/`DSC` before vs after recalibration, rating-level RPS/CE/TVD, artifact-weighted paired `ΔRPS` vs set-aware constant AND vs held-out LORO human baseline (both Exp 50's shrunk `λ = 0.1` `0.0816` and unshrunk `0.0876`) with Percentile, BCa, and Bayesian Dirichlet (`B = 10,000`) 95% intervals, plus old-cohort vs new-cohort breakdowns.
