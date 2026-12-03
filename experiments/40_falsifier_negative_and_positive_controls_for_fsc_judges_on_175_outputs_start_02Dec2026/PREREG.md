# Pre-registration: Negative and positive controls (falsifier) for `candidate-fsc-v1` and `FG8_3fam_struct` on 175 outputs (12-02-2026)

**Doc link:** `experiments/40_falsifier_negative_and_positive_controls_for_fsc_judges_on_175_outputs_start_02Dec2026/PREREG.md`

**Dated:** 12-02-2026, written before any test or analysis script for Experiment 40 was created or executed.
**Owner:** Brando Miranda. **Orchestrated by:** `Gemini 4 Carbon (High)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker). **Execution harness:** CPU-only (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`).
**Status & scope:** **Diagnostic, not confirmation.** All `50` tasks (`175` artifacts, `445` ratings) belong to the already-opened `DEV_HISTORY_445` panel under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs).

## 1. Question

Beating a cohort-aware constant forecast on an opened `50`-task panel could in principle arise from cohort-level or task-difficulty differences rather than genuine candidate-level discrimination within a task. When we subject the two leading `50`-task out-of-fold formal specification coverage (`FSC`) judges—`candidate-fsc-v1` (Experiment 29) and `FG8_3fam_struct` (Experiments 28 and 34)—to three structured negative-control null distributions (`NC1` shuffled forecasts within task, `NC2` permuted rater labels within cohort, and `NC3` shuffled artifact label histograms across tasks within cohort) alongside an out-of-fold positive-control oracle (`PC1` seeing each artifact's scalar human mean), do the real judges' gains (`dRPS`, `dCE`, `dTVD`) over `foldwise_set_aware_constant` fall strictly outside the `95%` null bands on ranked probability score (`RPS`)?

## 2. Controls and Hypotheses (fixed before seeing Experiment 40 numbers)

### 2.1 Three Negative Controls (`10,000` Monte Carlo draws each, `seed = 20261127`)
1. **`NC1_within_task_forecast_shuffle` (shuffled forecasts within task — strictest item-level falsifier):** Inside every task $t \in \{1,\dots,50\}$ (`3` candidate artifacts per task in `old`, `4` per task in `new`), independently permute the judge's six-probability forecast rows $\{Q_i : i \in \text{task } t\}$ across the candidates of task $t$, holding human histograms $P_i$ and `foldwise_set_aware_constant` $Q^{\text{const}}_i$ fixed. Preserves exact cohort identity and task-level forecast means while destroying all within-task candidate ordering.
2. **`NC2_permuted_rater_labels` (permuted individual rater labels within cohort):** Shuffle the `195` individual `old` integer rater scores across the `195` `old` rating slots (preserving each `old` artifact's exact rating count $n_i$) and shuffle the `250` individual `new` integer rater scores across the `250` `new` rating slots (preserving each `new` artifact's exact rating count $n_i$). Recompute permuted artifact histograms $P^{(b)}_i$ and recompute `foldwise_set_aware_constant` $Q^{\text{const},(b)}_i$ on each outer fold's `40` training tasks before scoring fixed $Q_i$. As a `new`-cohort sensitivity (`NC2b_within_rater_id_shuffle_new`), also permute each active Experiment 09 rater ID's scores strictly across the items rated by that specific rater ID in memory (`250`-rating `DEV_HISTORY_445` subset of the `251` committed rows; zero rater-level rows written).
3. **`NC3_shuffled_labels_across_tasks` (shuffled artifact label histograms across tasks within cohort):** Permute whole empirical human count/probability vectors $(C_i, P_i)$ across all `75` `old` artifacts and across all `100` `new` artifacts (preserving within-item multi-rater distributions and cohort marginals while breaking task and item alignment), recomputing `foldwise_set_aware_constant` $Q^{\text{const},(b)}_i$ on each fold's permuted training tasks. As a task-clustered sensitivity (`NC3b_task_block_shuffle_within_cohort`), permute the `25` `3`-item task label blocks across `old` tasks and the `25` `4`-item task label blocks across `new` tasks.

### 2.2 Positive Control (power verification)
- **`PC1_oof_ordinal_human_mean`:** Out-of-fold cumulative-logit forecast (`lib29.Ordinal(["human_mean"], alpha=0.0, m=0.0, objective="ce", const_mode="pooled")`) fitted on the `40` training tasks of each `cv5_fold` outer fold and evaluated on the `10` held-out tasks using only each artifact's scalar human mean $\bar{y}_i = \sum_{k=0}^5 k P_{i,k}$ (zero cohort indicator, zero direct access to histogram dispersion). Evaluated under the exact same `NC1`, `NC2`, and `NC3` procedures.

### 2.3 Pre-registered Hypotheses
- **H0_power (positive-control power gate):** `PC1_oof_ordinal_human_mean` achieves observed paired $\Delta\text{RPS}_{\text{obs}} < \text{null\_lo}_{2.5\%}$ across all three negative controls (`NC1`, `NC2`, `NC3`) on `pooled` (`50` tasks, `175` items), `old` (`25` tasks, `75` items), and `new` (`25` tasks, `100` items), verifying that all three tests have statistical power to detect genuine item-level signal even under the `74.0%`-fives `new` ceiling.
- **H1 (`candidate-fsc-v1` pooled falsifier):** On the `50`-task (`175`-artifact) pooled panel, `candidate-fsc-v1`'s observed paired $\Delta\text{RPS}_{\text{obs}}$ vs `foldwise_set_aware_constant` lies strictly outside (below) the two-sided `95%` null band $[\text{null\_lo}_{2.5\%}, \text{null\_hi}_{97.5\%}]$ ($\Delta\text{RPS}_{\text{obs}} < \text{null\_lo}_{2.5\%}$, equivalent to one-sided Monte Carlo $p_{\text{null}} = \frac{1 + \#\{b : \Delta\text{RPS}^{(b)} \le \Delta\text{RPS}_{\text{obs}}\}}{10{,}001} \le 0.025$) for **all three** negative controls (`NC1`, `NC2`, `NC3`).
- **H2 (`FG8_3fam_struct` pooled falsifier):** On the `50`-task (`175`-artifact) pooled panel, `FG8_3fam_struct`'s observed paired $\Delta\text{RPS}_{\text{obs}}$ vs `foldwise_set_aware_constant` satisfies $\Delta\text{RPS}_{\text{obs}} < \text{null\_lo}_{2.5\%}$ for **all three** negative controls (`NC1`, `NC2`, `NC3`).
- **H3 (within-cohort `NC1` item-level discrimination inside `old` and `new` separately):** Both `candidate-fsc-v1` and `FG8_3fam_struct` ALSO satisfy $\Delta\text{RPS}_{\text{obs}} < \text{null\_lo}_{2.5\%}(\text{NC1})$ inside `old` (`75` items) AND inside `new` (`100` items) separately.

## 3. Primary and Secondary Metrics

1. **Primary metrics (first columns in every table, lower is better):**
   - Normalized `RPS`, `CE` ($\epsilon = 10^{-6}$ floor), and `TVD`, with `10,000`-draw task-cluster bootstrap `95%` confidence intervals (`seed = 20261127`), plus paired differences `dRPS`, `dCE`, `dTVD` vs `foldwise_set_aware_constant`.
   - Null `95%` bands $[\text{null\_lo}_{2.5\%}, \text{null\_hi}_{97.5\%}]$, null means, null-excess gains ($\Delta\text{RPS}_{\text{obs}} - \mathbb{E}_{\text{null}}[\Delta\text{RPS}]$), and exact Monte Carlo p-values $p_{\text{null}}$ on `dRPS`, `dCE`, and `dTVD`.
2. **Secondary metrics (at the end of tables only, never the headline):**
   - Signed bias (`mean(E[Q]) - mean(E[P])` on `0..5`), `Spearman`, and `Pearson` with `95%` task-cluster bootstrap intervals.

## 4. Data and SHA-256 Pins

| Input | Path | SHA-256 |
| --- | --- | --- |
| `DEV_HISTORY_445` artifact table (`175` items, `50` tasks, `445` ratings) | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv` | `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e` |
| `candidate-fsc-v1` OOF forecasts (`175` items) | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv` | `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8` |
| Phase 0 OOF forecasts (`constant_set`, `FG8_3fam_struct`) | `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv` | `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98` |
| Experiment 09 `33` `native_main` CSVs (in-memory roster-ID permutation check `NC2b` only) | `experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings/*__native_main_*.csv` | Combined suffix+file digest: `39fcdfd760764797657cb8c7fe8d5881c3dc27084ea7601e212e9f32fe1f9e6c` |

## 5. Exact Pass/Fail Rule, Falsifier, What Counts as "Beats", Completeness Gate, Hardware, and Cost

- **Resampling:** Task-cluster bootstrap (`50` tasks pooled, `25` old, `25` new), `10,000` draws, `seed = 20261127`; null permutation distributions use `10,000` draws initialized deterministically from `seed = 20261127` (`SeedSequence(20261127)` child streams per control so controls are mutually independent and reproducible).
- **What counts as "beats":**
  - Against `foldwise_set_aware_constant`: paired `dRPS` `95%` task-cluster bootstrap CI strictly `< 0` AND point `dCE <= 0`, `dTVD <= 0`.
  - Against a negative-control null distribution $c$: observed `dRPS` strictly below the `2.5`th percentile of the null distribution ($\Delta\text{RPS}_{\text{obs}} < \text{null\_lo}_{2.5\%}(c)$).
- **Falsifier & exact pass/fail rule (fixed before running):**
  - If `H0_power` fails (`PC1` fails to clear `< null_lo_2.5%`), report **`INCONCLUSIVE — TEST LACKS POWER`**.
  - Otherwise, if **either** `H1` (`candidate-fsc-v1` on `NC1`, `NC2`, `NC3` pooled) **or** `H2` (`FG8_3fam_struct` on `NC1`, `NC2`, `NC3` pooled) fails ($\Delta\text{RPS}_{\text{obs}} \ge \text{null\_lo}_{2.5\%}$ on any of the three controls), that judge is **NOT shown to track item-level signal**, overall Experiment 40 verdict is **`FAIL (diagnostic — judge NOT shown to track item-level signal)`**, and `results.md` states this plainly in the bottom line.
  - If `H0_power`, `H1`, and `H2` all hold:
    - If `H3` also holds (both judges clear `NC1` within-task shuffle on `old` AND on `new` separately), overall verdict is **`PASS (diagnostic)`**.
    - If `H1` and `H2` hold on `pooled` but `H3` fails on `old` or `new` for either judge, overall verdict is **`PARTIAL PASS / COHORT FAIL (diagnostic)`** and `results.md` states plainly in the bottom line that the failing judge is **NOT shown to track item-level signal inside that cohort**.
- **Completeness & privacy gates:** `175/175` artifacts (`50/50` tasks, `445/445` ratings), `0` failed or skipped entries, SHA-256 verification on all inputs, zero rater names, zero emails, zero `(rater_id, item_id)` rows.
- **Hardware & cost:** CPU-only on `skampere1`, `$0.00` API spend, `0` model calls.
