# Pre-registration: Leave-one-judge-out and leave-one-feature-out ablation of `candidate-fsc-v1` on 175 outputs (12-02-2026)

**Doc link:** `experiments/42_leave_one_judge_and_feature_out_ablation_of_candidate_fsc_v1_start_02Dec2026/PREREG.md`

**Dated:** 12-02-2026, written before any test or script for Experiment 42 was created or executed.
**Owner:** Brando Miranda. **Orchestrated by:** `Gemini 4 Carbon (High)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker). **Execution harness:** CPU-only (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`).
**Status & scope:** **Diagnostic, not confirmation.** All `50` tasks (`175` artifacts, `445` ratings) belong to `DEV_HISTORY_445` under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs).

## 1. Question

`candidate-fsc-v1` (Experiment 29) fits five out-of-fold cumulative-logit heads over nine inputs: five frontier LLM judge features (`astra`, `opus`, `h4_astra`, `h4_argon`, `h4_opus`) and four code/Lean structural features (`thm_ratio`, `excess_thm_log`, `ident_jaccard`, `edit_similarity`). When we refit `candidate-fsc-v1` from scratch under its exact recorded fold specifications (`folds 0,2,4: CE, alpha=0, mix=0.25, T=1`; `fold 1: RPS, alpha=0, mix=0, T=1`; `fold 3: CE, alpha=0, mix=0, T=1`) while dropping (a) each of the `9` inputs one at a time, (b) each of the `3` frontier model families (`{astra, h4_astra}`, `{opus, h4_opus}`, `{h4_argon}`), and (c) all `4` structural features (`judges_only_5`) or all `5` judge features (`structural_only_4`), **does any single input or model family carry the constant-beating result**, and which individual inputs have statistically separated marginal `RPS` contributions?

## 2. Ablation Conditions and Hypotheses (fixed before seeing Experiment 42 numbers)

### 2.1 Refit Conditions (`14` ablations + `1` full `9`-input reproduction check, zero hyperparameter re-selection)
1. **Single-input leave-one-out (`9` conditions):**
   - Judge-input LOOs (`5`): `drop_astra`, `drop_opus`, `drop_h4_astra`, `drop_h4_argon`, `drop_h4_opus`.
   - Structural-feature LOOs (`4`): `drop_thm_ratio`, `drop_excess_thm_log`, `drop_ident_jaccard`, `drop_edit_similarity`.
2. **Leave-one-judge-family-out (`3` conditions — removing both `H2` and `H4` views of the same vendor model):**
   - `drop_family_astra` (`drop {astra, h4_astra}`), `drop_family_opus` (`drop {opus, h4_opus}`), `drop_family_argon` (`drop {h4_argon}`, identical to `drop_h4_argon`, reported in both views for clarity).
3. **Modality-group ablations (`2` conditions):**
   - `drop_all_4_structural` (`judges_only_5`: `{astra, opus, h4_astra, h4_argon, h4_opus}`),
   - `drop_all_5_judges` (`structural_only_4`: `{thm_ratio, excess_thm_log, ident_jaccard, edit_similarity}`).

Every fold's `optimizer_success`, `train_loss`, and `weight_norm` are logged explicitly (never hiding non-converged L-BFGS-B runs, especially on Fold 1's unpenalized `RPS` objective).

### 2.2 Hypotheses
- **H1 (no single input or single model family carries the constant-beating result):** All `9` single-input leave-one-out refits AND all `3` leave-one-judge-family-out refits still **beat `foldwise_set_aware_constant`** on the `50`-task (`175`-artifact) pooled panel (`paired dRPS(ablated - set_const)` `95%` task-cluster bootstrap CI strictly `< 0`, AND point `dCE <= 0`, `dTVD <= 0`).
- **H2 (LLM judge inputs collectively carry substantial signal beyond structural counts):** Dropping all `5` LLM judge inputs (`drop_all_5_judges` / `structural_only_4`) significantly degrades pooled `RPS` relative to full `candidate-fsc-v1` (`paired dRPS(structural_only_4 - full)` `95%` task-cluster bootstrap CI strictly `> 0`).
- **H3 (marginal attribution diagnostic):** Identify every single input or group whose removal significantly worsens `RPS` relative to full `candidate-fsc-v1` (`paired dRPS(ablated - full)` `95%` CI strictly `> 0`). Based on standardized fold weights (`h4_argon` `1.40..3.70`, `thm_ratio` `0.99..1.42`), we predict `drop_thm_ratio` and/or `drop_h4_argon` produce the largest positive `dRPS(ablated - full)` degradation among single inputs (`H3` is an attribution check; overall pass/fail depends on `H1` and `H2`).

## 3. Metrics, Data & SHA-256 Pins

1. **Primary metrics (first in every table, lower is better):** `RPS`, `CE` ($\epsilon = 10^{-6}$ floor), and `TVD`, with `10,000`-draw task-cluster bootstrap `95%` CIs (`seed = 20261127`), paired `dRPS`, `dCE`, `dTVD` vs `foldwise_set_aware_constant`, and paired `dRPS_vs_full` (`ablated - candidate-fsc-v1`, positive = removing the input hurts).
2. **Secondary metrics (at the end of tables only, never headline):** Signed bias (`J - H` on `0..5`), `Spearman`, and `Pearson` with `95%` task-cluster bootstrap CIs.
3. **SHA-256 pins:**
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/parameters.json`: `af2a6fb6f9c88e5d56851a30517c4435b6745b0ad93f55ec6401eb435d879504`
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv`: `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8`

## 4. Exact Pass/Fail Rule, Falsifier, What Counts as "Beats", Completeness Gate, Hardware, and Cost

- **Resampling:** Task-cluster bootstrap (`50` tasks pooled, `25` old, `25` new), `10,000` draws, `seed = 20261127` (shared bootstrap task draws across all `15` models so every paired interval is exact).
- **What counts as "beats":**
  - Against `foldwise_set_aware_constant`: paired `dRPS` `95%` CI strictly `< 0` and point `dCE <= 0`, `dTVD <= 0`.
  - Significant single-input necessity (`full` beats `ablated`): paired `dRPS(ablated - full)` `95%` CI strictly `> 0` (`lower_95 > 0`).
- **Falsifier & pass/fail rule:**
  - **Falsifier:** If dropping any single input (`9` LOFOs) or single model family (`3` LOJFOs) causes `candidate-fsc-v1` to fail to beat `foldwise_set_aware_constant` (`dRPS` `95%` CI upper bound `>= 0` or `dCE > 0` or `dTVD > 0`), then that single input/family carries the result (`H1 = FALSE`).
  - **Verdict:** **`PASS — NO SINGLE INPUT CARRIES THE RESULT (diagnostic)`** if `H1` and `H2` hold and the `9`-input refit reproduces published `candidate-fsc-v1` pooled `RPS` within `1e-5` (and per-cell probability within `5e-3` across `SciPy 1.17.1` vs `SciPy 1.18.1`; see Amendment 1 below); otherwise **`FAIL — SINGLE INPUT CARRIES THE RESULT (diagnostic)`** (or `FAIL — JUDGES DO NOT BEAT STRUCTURAL ONLY (diagnostic)` if `H2` fails), reported plainly with zero retuning.
- **Completeness gate:** `175/175` artifacts (`50/50` tasks, `445/445` ratings) across all `14` unique refit configurations $\times 5$ folds (`70/70` fold fits executed and logged, `0` dropped entries, zero rater names or rater-level rows).
- **Hardware & cost:** CPU-only (`no model, python on skampere1`), `$0.00` spend, `0` model calls.

## Amendment 1 (12-02-2026, during unit-test alignment check, before any ablation was run)

Unit test `test_full_refit_reproduces_published_candidate_fsc_v1` ran the `9`-input full refit alone (before any leave-one-out ablation ran) and measured `SciPy 1.17.1` (`NumPy 2.2.6`, `Python 3.12.3` on `skampere1`) against `per_artifact_predictions.csv` (`SciPy 1.18.1`, `NumPy 2.5.5`, `Python 3.13` in Experiment 29): pooled `RPS` matches to **`6.09e-06`** (`0.0684262` vs `0.0684323`, `< 1e-5`), while per-cell probability `max_abs_diff` is `0.00011–0.00021` on `CE` folds `0,2,3,4` and `0.00233` (`< 5e-3`) on unpenalized `RPS` Fold `1` due to finite-difference `L-BFGS-B` step differences across `SciPy 1.17.1` vs `1.18.1` (replaying saved weights in `parameters.json` matches `per_artifact_predictions.csv` to `< 1e-12`). All paired `dRPS_vs_full` contrasts compare each `SciPy 1.17.1` ablation refit against the `SciPy 1.17.1` full refit (eliminating optimizer-version drift), and published `per_artifact_predictions.csv` is also scored alongside it. Zero ablation metrics were computed prior to this amendment.
