# Pre-registration: Evaluate FSC judges on the hard non-ceiling stratum of the 175 outputs chosen without ratings (12-01-2026)

**Doc link:** `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/PREREG.md`

**Dated:** 12-01-2026, written before any script for Experiment 37 was written or executed.
**Owner:** Brando Miranda. **Run by:** `ub9sc` (`ultimate brando9 scalable coworker`), CPU analysis (`no model, python on skampere1`).
**Status & scope:** **Diagnostic, not confirmation (exploratory small-stratum check).** All `175` artifacts (`50` tasks, `445` ratings) belong to `DEV_HISTORY_445` under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs).

## 1. Question

On the `100` new frontier artifacts, `185/250` (`74.0%`) of `DEV_HISTORY_445` human ratings are `5`s, making the cohort-wide constant nearly "all `5`s". When we stratify the `100` new artifacts **without looking at any human rating value** using the pre-computed Experiment 30 judge-ensemble rank score (`Top-25` hard/uncertain items vs `Middle-50` vs `Bottom-25` consensus-ceiling items), and similarly stratify the `75` old artifacts into three `25`-item tertiles using the rating-free `H3`-free 5-judge uncertainty score, does `candidate-fsc-v1` (and `FG8_3fam_struct`, `FG8 + thm_ratio`, `h4_struct`, `H2_opus`, `H2_astra`, plus `F8` on the `20` test tasks) beat the set-aware constant where the constant is **not** "all `5`s"?

## 2. Rating-Free Stratifiers (fixed before seeing stratum scores)

1. **New cohort (`100` items, `25` tasks) — Primary stratifier:** Exact ranks `1..100` from `experiments/30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026/results/next_ratings_priority_all_new_items_11-27-2026.csv` (`Top-25`: ranks `1..25`; `Middle-50`: ranks `26..75`; `Bottom-25`: ranks `76..100`). That score equals `disagreement_std + non_ceiling_uncertainty + 0.5 / (1 + n_ratings)` across six logged judge distributions and uses **zero** human rating values.
2. **New cohort — Purely count-free sensitivity stratifier:** Rank the `100` new items by `disagreement_std + non_ceiling_uncertainty` alone (dropping `0.5 / (1 + n_ratings)`, ties broken by `item_id`) into `Top-25`, `Middle-50`, and `Bottom-25`.
3. **Old cohort (`75` items, `25` tasks) — Rating-free `H3`-free tertiles:** Across the five `H3`-free cached judge distributions (`H2_astra` 3-call histogram, `H2_opus` 3-call histogram, `H4_astra`, `H4_argon`, `H4_opus`), compute `score_old = std_ddof1(expected_scores) + (entropy(mean_prob) / log(6)) * (1 - mean_prob[5])` (zero human ratings, zero rating counts, zero `H3`), sort descending (ties broken by `item`), and split `75 = 25 (Old Hard/Uncertain T1) + 25 (Old Mid T2) + 25 (Old Low-Uncertainty T3)`.

## 3. Hypotheses (fixed before seeing Experiment 37 numbers)

- **H1 (strict `RPS` win on the hard `New Top-25` stratum):** Inside `New Top-25` (`ranks 1..25` of Exp 30, `25` artifacts, `61` ratings in `DEV_HISTORY_445`), `candidate-fsc-v1` achieves lower point `RPS`, `CE`, and `TVD` than `foldwise_set_aware_constant` AND its paired `95%` task-cluster bootstrap `dRPS` interval lies strictly `< 0` (`upper_95 < 0`). (We also report whether paired `dCE` CI `< 0`, and check against an **oracle LOTO constant computed inside `New Top-25` alone** as a harsher diagnostic reference.)
- **H2 (ceiling compression on `New Bottom-25`):** Inside `New Bottom-25` (`ranks 76..100` of Exp 30, `25` artifacts, `70` ratings, `66/70` fives), both `candidate-fsc-v1` and `foldwise_set_aware_constant` sit near the ceiling: `candidate-fsc-v1` has `RPS <= 0.030` AND its absolute `RPS` gain over `foldwise_set_aware_constant` is strictly smaller in magnitude than on `New Top-25` (`|dRPS(New Bottom-25)| < |dRPS(New Top-25)|`). We also report explicitly whether the `New Bottom-25` paired `dRPS` 95% CI includes `0` or excludes `0`.

## 4. Metrics, Data & SHA-256 Pins

1. **Primary metrics (first in all tables, lower is better):** `RPS`, `CE` ($\epsilon = 10^{-6}$ floor), and `TVD`, plus paired differences (`dRPS`, `dCE`, `dTVD`) against `foldwise_set_aware_constant` (and secondary reference against the oracle within-stratum LOTO constant).
2. **Secondary metrics (never the headline):** Signed bias (`mean(E[J]) - mean(Y)` on `0..5` with both means), human five-rate, `ICC(A,1)`, Spearman, and Pearson.
3. **SHA-256 pins (verified before any metric runs):**
   - `experiments/30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026/results/next_ratings_priority_all_new_items_11-27-2026.csv`: `f63083db07528da54ab7b110a3decbc7ed8ac2aa3abe651142f61d78ae1b4d37`
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv`: `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8`
   - `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv`: `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98`
   - `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/judge_scores_h2_11-26-2026.csv`: `1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3`
   - `experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026/human_ratings_new_11-24-2026.csv`: `cf1b57ac83279c517ba0722a89d8b5d4977d50abe46d3adc1d63b35ba3f72ee8`

## 5. Resampling, Exact Pass/Fail Rule, Completeness Gate, Hardware, and Cost

- **Resampling:** Task-cluster bootstrap resampling whole tasks present in each stratum with replacement, **`10,000` draws**, **`seed = 20261127`**.
- **What counts as "beats":** Paired `dRPS` 95% task-cluster bootstrap CI strictly `< 0` AND point `dCE <= 0`, `dTVD <= 0`.
- **Exact pass and fail rule:**
  - **Overall Experiment 37 diagnostic verdict = `PASS (diagnostic, exploratory)`** if and only if `H1` holds (`candidate-fsc-v1` beats `foldwise_set_aware_constant` with paired `dRPS` 95% CI strictly `< 0` and point `dCE <= 0`, `dTVD <= 0` on `New Top-25`) AND `H2` holds, and `100%` completeness passes.
  - If `H1`'s paired `RPS` interval includes `0`, report **`FAIL (diagnostic, exploratory): no statistically separated RPS gain on the hard top-25 stratum`** plainly without retuning.
- **Completeness gate:** All `100/100` new items (`25 + 50 + 25`) and all `75/75` old items (`25 + 25 + 25`) accounted for (`445` total ratings in `DEV_HISTORY_445`, plus `254`-new-rating `11-30` sensitivity on `New Top-25` / `Middle-50` / `Bottom-25`), `0` dropped or skipped items.
- **Hardware & cost:** CPU-only (`no model, python on skampere1`), `$0.00` spend, `0` model calls.
