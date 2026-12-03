# Pre-registration: Evaluate FSC judges per rater and under leave-rater-out refits on the 100 new outputs (12-01-2026)

**Doc link:** `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/PREREG.md`

**Dated:** 12-01-2026, written before any script for Experiment 36 was written or executed.
**Owner:** Brando Miranda. **Run by:** `ub9sc` (`ultimate brando9 scalable coworker`), CPU analysis (`no model, python on skampere1`).
**Status & scope:** **Diagnostic, not confirmation.** Evaluates the `H` (human-rater) axis on existing Experiment 09 ratings (`DEV_HISTORY_445` and the `251`-row committed CSV state) under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs; roster IDs only, zero rater names, zero rater-level `(rater_id, item_id)` rows in any output or `.tex`).

## 1. Question

Two raters (`T05`: `100` ratings; `T08`: `100` ratings) contribute `200` of the `251` committed non-coordinator Experiment 09 main-round ratings (`200` of `250` in `DEV_HISTORY_445`), with the remaining `51` ratings (`50` in `DEV_HISTORY_445`) spread across `T12` (`30`), `T06` (`16`), `V04` (`3`), `T10` (`1`), and `V02` (`1`). Does the judge's `RPS` advantage over the cohort constant survive (a) when scored against one rater slice at a time (`T05` alone, `T08` alone, `T12` alone, `T06` alone, and `Rest = non-{T05, T08}` pooled) and (b) under strict `H`-disjoint out-of-fold refits (`Train-H = T05 -> Test-H = T08`, `Train-H = T08 -> Test-H = T05`, and `Train-H = {T05, T08} -> Test-H = Rest`)?

## 2. Hypotheses (fixed before seeing Experiment 36 numbers)

- **H1 (consistent negative `dRPS` across rater slices and `H`-disjoint refits):**
  1. For fixed `candidate-fsc-v1` (zero refit), point `dRPS = RPS(judge, slice) - RPS(LOTO_slice_constant, slice)` is strictly negative (`< 0`, same beneficial sign) on `T05` (`100` items, `25` tasks), `T08` (`100` items, `25` tasks), and `Rest = non-{T05, T08}` (`>=45` items across `25` tasks), AND the paired `95%` task-cluster bootstrap CI lies strictly `< 0` on both `T05` and `T08`.
  2. Under `H`-disjoint 5-fold OOF refits of `candidate-fsc-v1`'s recorded fold specifications (no hyperparameter re-selection), both `Train-T08 -> Test-T05` and `Train-T05 -> Test-T08` have negative point `dRPS` against the training-rater fold constant.
- **H2 (non-inferiority within `+0.02` of pairwise human-vs-human `RPS`):** On the `100` shared items (`25` tasks) where deterministic one-hot human-vs-human agreement `T08 vs T05` has `RPS = 0.0760` (`Experiment 26`), fixed `candidate-fsc-v1` achieves single-rater `RPS <= 0.0760 + 0.02 = 0.0960` against `T05` AND `RPS <= 0.0960` against `T08`. We also report the exact two-sided difference `RPS(judge, rater) - 0.0760` (noting that calibrated probability forecasts can achieve `RPS < 0.0560`, more than `0.02` *lower* than deterministic one-hot human scores because fractional probabilities avoid quadratic `0.20` threshold penalties on `4`-vs-`5` splits).

## 3. Metrics (order fixed across all tables)

1. **Primary metrics (headline, first three columns of every table, lower is better):**
   - Normalized `RPS`, `CE` ($\epsilon = 10^{-6}$ floor), and `TVD` against each target slice's empirical item histograms, averaged equally across rated items in that slice, plus paired differences (`dRPS`, `dCE`, `dTVD`) against the slice's leave-one-task-out (Track A) or training-rater fold-wise (Track B) constant.
2. **Secondary metrics (never the headline):**
   - Signed bias (`mean(E[J]) - mean(Y)` on `0..5`, with both means) and `ICC(A,1)`.
   - Spearman and Pearson correlations (explicitly reported as `undefined (zero target variance)` on `T06` where all `16` scores equal `5`, never silently omitted).

## 4. Data, Forecast Sources, and SHA-256 Pins

| Input | Path | SHA-256 | Provenance (model & harness) |
| --- | --- | --- | --- |
| Experiment 09 `33` `native_main` CSVs (joined by `(rater_id, item_id)`, coordinator `A1` excluded) | `experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings/*__native_main_*.csv` | Combined suffix+file digest: `39fcdfd760764797657cb8c7fe8d5881c3dc27084ea7601e212e9f32fe1f9e6c` | `33` personal Sheet CSV snapshots (`251` non-`A1` numeric ratings across `7` active roster IDs; `26` roster IDs have `0` numeric scores) |
| `DEV_HISTORY_445` consolidated table (`175` items, `50` tasks) | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv` | `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e` | Old `195` ratings + cached H2/H4/structural features + `cv5_fold` |
| `candidate-fsc-v1` OOF forecasts & recorded fold hyperparameters | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv` & `parameters.json` | `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8` & `af2a6fb6f9c88e5d56851a30517c4435b6745b0ad93f55ec6401eb435d879504` | CPU cumulative-logit OOF on cached H2 (`Astra`, `Opus`) + H4 (`Astra`, `Argon`, `Opus`) + 4 structural counts |
| Phase 0 OOF forecasts (`FG8_3fam_struct`, `FG8 + thm_ratio`, `h4_struct`) | `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv` | `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98` | CPU OOF fits from Exp 34 |
| Raw H2 repeat scores (`H2_astra`, `H2_opus`) | `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/judge_scores_h2_11-26-2026.csv` | `1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3` | `gpt-6-astra` Codex CLI + `claude-opus-5-5` Claude Code on new 100 |

## 5. Resampling, Exact Pass/Fail Rule, Completeness Gate, Privacy, Hardware, and Cost

- **Resampling:** Task-cluster bootstrap resampling whole tasks with replacement among the tasks present in each target slice (`25` tasks for `T05`, `T08`, `Rest`, and Track B; `20` tasks for `T12`; `5` tasks for `T06`), **`10,000` draws**, **`seed = 20261127`**.
- **Standalone minimum-task gate (explicitly logged, never silently dropped):** Standalone per-rater bootstrap requires `>= 5` distinct tasks. Active roster IDs below `5` tasks (`V04`: `3` items / `3` tasks; `T10`: `1` item / `1` task; `V02`: `1` item / `1` task) and the `26` zero-score roster IDs (including coordinator `A1`) are explicitly enumerated in the completeness ledger, and `V04`, `T10`, `V02` are retained inside the `Rest = non-{T05, T08}` pooled target slice (`51` ratings across `251`-row live CSVs; `50` ratings sensitivity matching `DEV_HISTORY_445`).
- **What counts as "beats":** Forecast $A$ **beats** baseline $B$ on a slice if and only if the paired `RPS` 95% task-cluster bootstrap CI lies strictly `< 0` AND point `dCE <= 0` and `dTVD <= 0`.
- **Exact pass and fail rule:**
  - **Overall Experiment 36 diagnostic verdict = `PASS (diagnostic)`** if and only if **both** `H1` (clauses 1 and 2) **and** `H2` (`RPS <= 0.0960` on both `T05` and `T08`) hold, and the completeness/privacy gates pass.
  - Otherwise report **`FAIL (diagnostic)`** plainly without retuning. Because `200/251` ratings come from two raters (`T05`, `T08`), even a `PASS (diagnostic)` is strictly an in-hand diagnostic and **not** a Wave-2 `H`-disjoint confirmation.
- **Privacy gate:** Roster IDs only (`T05`, `T08`, etc.) in JSON/CSV/`results.md`; zero rater names anywhere; zero `(rater_id, item_id)` rater-level rows in any file; `.tex` fragment reports multi-item target-slice summaries only.
- **Hardware & cost:** CPU-only (`no model, python on skampere1`), `$0.00` spend, `0` model calls.
