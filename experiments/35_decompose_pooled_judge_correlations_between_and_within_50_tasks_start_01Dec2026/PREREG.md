# Pre-registration: Decompose pooled judge correlations between and within the 50 old and new tasks (12-01-2026)

**Doc link:** `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/PREREG.md`

**Dated:** 12-01-2026, written before any script for Experiment 35 was written or executed.
**Owner:** Brando Miranda. **Run by:** `ub9sc` (`ultimate brando9 scalable coworker`), CPU analysis (`no model, python on skampere1`).
**Status & scope:** **Diagnostic, not confirmation.** All 50 tasks (`175` artifacts, `445` ratings) belong to `DEV_HISTORY_445` under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs).

## 1. Question

When the `25` old tasks (`75` artifacts, `195` expert ratings, mean `2.627` on `0..5`) and `25` new tasks (`100` frontier-agent artifacts, `250` ratings in `DEV_HISTORY_445`, mean `4.578` on `0..5`) are pooled, how much of each judge's pooled Spearman and Pearson correlation comes solely from between-cohort set identity rather than within-cohort discrimination, what are the within-cohort proper scores (`RPS`, `CE`, `TVD`) and correlations with task-cluster intervals, and does pooled correlation misrank judges relative to `RPS`?

## 2. Hypotheses (fixed before seeing Experiment 35 numbers)

- **H1 (cohort-gap dominance of pooled Spearman):** A pure set-only predictor $I_{\text{new}} = \mathbf{1}\{\text{set} = \text{new}\}$ (which knows only whether an artifact comes from the old or new cohort and assigns zero within-cohort rank) reproduces at least `85%` of the pooled Spearman correlation of **both** (a) `candidate-fsc-v1` across all `50` tasks (`175` artifacts, `DEV_HISTORY_445`) and (b) the Experiment 27 `F8` head on the `20` held-out test tasks (`70` artifacts, `DEV_HISTORY_445`):
  $$R_{\rho}(J) = \frac{\rho(I_{\text{new}}, \bar{Y})}{\rho(\mathbb{E}[J], \bar{Y})} \ge 0.85.$$
  Alongside $R_{\rho}(J)$, we compute the exact law-of-total-covariance decomposition of pooled Pearson $r_{\text{pool}} = r_{\text{between\_contrib}} + r_{\text{within\_contrib}}$ and report $S_{\text{between}}^{\text{cov}} = \mathrm{Cov}_{\text{between}}(\mathbb{E}[J], \bar{Y}) / \mathrm{Cov}_{\text{total}}(\mathbb{E}[J], \bar{Y})$.
- **H2 (within-cohort rank signal of `candidate-fsc-v1`):** Inside **each** cohort separately (`25` old tasks / `75` artifacts and `25` new tasks / `100` artifacts), `candidate-fsc-v1` has positive Spearman correlation with human artifact means whose 95% task-cluster bootstrap interval strictly excludes `0` (`lower_95 > 0` on both `old` and `new`).
- **H3 (proper-score ordering invariance vs correlation disagreement):** Across the six 50-task judge forecasts (`candidate-fsc-v1`, `FG8_3fam_struct`, `FG8_3fam_struct + thm_ratio`, `h4_struct`, `H2_opus`, `H2_astra`), the ordering by pooled `RPS` is identical to the ordering by mean paired `dRPS` against `foldwise_set_aware_constant`, whereas pooled Spearman disagrees with pooled `RPS` on the ordering of at least one pair of judges.

## 3. Metrics (order fixed across all tables)

1. **Primary metrics (headline, first three columns of every table, lower is better):**
   - Normalized Ranked Probability Score (`RPS`, five-threshold mean on `[0, 1]`, averaged within artifact then equally across artifacts).
   - Cross-Entropy (`CE`, natural log against distributions smoothed once at $\epsilon = 10^{-6}$ and renormalized, matching Experiments 27–34).
   - Total Variation Distance (`TVD`, $\frac{1}{2}\sum_{r=0}^5 |q_i(r) - \hat{p}_i(r)|$, averaged equally across artifacts).
   - Paired differences `judge - set_aware_constant` on `RPS`, `CE`, and `TVD`.
2. **Secondary metrics (diagnostic columns at the end, never the headline):**
   - Signed bias (`mean(E[J]) - mean(Y)` on the `0..5` scale, reported with both means) and `ICC(A,1)` (one-way/two-way absolute agreement on artifact means).
   - Pooled Spearman $\rho_{\text{pool}}$, within-cohort-rank Spearman $\rho_{\text{within\_rank}}$ (ranks computed inside `old` and `new` separately, normalized to $(0, 1]$), old-only Spearman $\rho_{\text{old}}$, new-only Spearman $\rho_{\text{new}}$, and set-only ratio $R_{\rho}(J)$.
   - Pooled Pearson $r_{\text{pool}}$, exact decomposition $r_{\text{pool}} = r_{\text{between\_contrib}} + r_{\text{within\_contrib}}$, covariance share $S_{\text{between}}^{\text{cov}}$, old-only Pearson $r_{\text{old}}$, and new-only Pearson $r_{\text{new}}$.

## 4. Data, Forecast Sources, and SHA-256 Pins (zero refit on test)

All inputs are existing public/anonymized files in this repository; zero `sealed/` paths and zero rater names are read or written:

| Input | Path | SHA-256 | Provenance (model & harness) |
| --- | --- | --- | --- |
| `DEV_HISTORY_445` consolidated table (`175` items, `50` tasks, `445` ratings) | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv` | `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e` | `195` old expert ratings + `250` Exp 09 ratings; cached H2/H3/H4/structural features |
| `DEV_HISTORY_445` raw H2 repeat scores (`175` items) | `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/judge_scores_h2_11-26-2026.csv` | `1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3` | `H2_astra`: `gpt-6-astra` `high` (OpenAI Responses API on old 75; Codex CLI on new 100). `H2_opus`: `claude-opus-5-5` (Vals gateway `max` on old 75; Claude Code `high` on new 100) |
| `candidate-fsc-v1` OOF forecasts (`175` items) | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv` | `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8` | CPU cumulative-logit OOF on H2 (`Astra`, `Opus`) + H4 (`gpt-6-astra` Codex CLI, `gemini-4-argon-high` Antigravity CLI, `claude-opus-5-5` Antigravity/Claude CLI) + 4 structural counts |
| Phase 0 OOF forecasts (`constant_set`, `FG8_3fam_struct`, `FG8 + thm_ratio`, `h4_struct`) | `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv` | `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98` | CPU OOF fits from Exp 34 (`Python 3.13`, `NumPy 2.5.5`, `SciPy 1.18.1`) |
| `11-30-2026` re-score new ratings (`254` new ratings) | `experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026/human_ratings_new_11-24-2026.csv` | `cf1b57ac83279c517ba0722a89d8b5d4977d50abe46d3adc1d63b35ba3f72ee8` | Anonymized `11-30-2026` Sheet sync (`195` old + `254` new = `449` ratings; sensitivity check on the `20` test tasks) |
| `11-30-2026` re-score old ratings (`195` old ratings) | `experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026/human_ratings_old_11-24-2026.csv` | `7960c1bef3c08406dc4f48d79727dbf73c4813e28edc5f3331bd28b0277fde00` | Anonymized old expert ratings |

For the `20`-task `exp27_split` test evaluation (`70` test items), `F8` (`astra`, `opus`, `h3_score`, `h3_expected`, `CE`, $\alpha=0$, $m=0$, $T=1$) is fit on the `30` non-test tasks (`105` items) of `DEV_HISTORY_445` exactly as in Experiments 29 and 30 (verified to match `RPS = 0.0737`) and held fixed without refitting when scored on both the `250`-rating and `254`-rating test sets.

## 5. Resampling, Exact Pass/Fail Rule, Completeness Gate, Hardware, and Cost

- **Resampling:** Nonparametric task-cluster bootstrap resampling whole tasks with replacement (`50` tasks pooled, `25` old, `25` new, `20` on `exp27_split` test), **`10,000` draws**, **`seed = 20261127`**. Paired comparisons resample the exact same task draw. Where a bootstrap draw happens to pick tasks from only one cohort or yields zero variance on a correlation vector, undefined draw values are counted explicitly and percentiles use finite draws only (logged in JSON, never silently dropped).
- **What counts as "beats":** Forecast $A$ **beats** baseline $B$ if and only if the paired `RPS` 95% task-cluster bootstrap interval of $A - B$ lies strictly below `0` (`upper_95 < 0`) AND point `CE` and `TVD` of $A$ are less than or equal to those of $B$ (`dCE <= 0`, `dTVD <= 0`). Beating the constant on `DEV_HISTORY_445` is diagnostic only and never establishes a trustworthy judge.
- **Exact pass and fail rule:**
  - **Overall Experiment 35 diagnostic verdict = `PASS (diagnostic)`** if and only if **both** `H1` (`R_rho >= 0.85` on both 50-task `candidate-fsc-v1` and 20-task `F8`) **and** `H2` (`candidate-fsc-v1` within-cohort Spearman 95% CI strictly `> 0` on both `old` and `new`) hold, and the completeness gate passes.
  - Otherwise, report **`FAIL (diagnostic)`** and state plainly which hypothesis failed (`H1`, `H2`, or `H3`), without altering `0.85` or any definition after observing results.
- **Completeness gate:** `175/175` artifacts (`50` tasks, `445` ratings) in the 50-task analysis and `70/70` test artifacts (`20` tasks) in both `250`-rating and `254`-rating test analyses; SHA-256 verification of all six pinned files before any metric runs; `0` failed or skipped artifacts.
- **Hardware & cost:** CPU-only execution (`no model, python on skampere1`), `$0.00` API spend, `0` model calls.
