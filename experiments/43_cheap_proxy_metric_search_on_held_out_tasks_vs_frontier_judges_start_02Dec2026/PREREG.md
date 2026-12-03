# Pre-registration: Cheap proxy-metric search vs constant baselines and frontier judges (12-02-2026)

**Doc link:** `experiments/43_cheap_proxy_metric_search_on_held_out_tasks_vs_frontier_judges_start_02Dec2026/PREREG.md`

**Dated:** 12-02-2026, written before any test or script for Experiment 43 was created or executed.
**Owner:** Brando Miranda. **Orchestrated by:** `Gemini 4 Carbon (High)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker). **Execution harness:** CPU-only (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`).
**Status & scope:** **Diagnostic, not confirmation.** Evaluates `DEV_HISTORY_445` (`50` tasks, `175` artifacts, `445` ratings; `20` train / `10` val / `20` test tasks on `exp27_split` + `50`-task `cv5_fold` nested OOF) under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs).

## 1. Question

Can zero-cost syntactic, structural, and strong-tests-style Lean heuristics (`thm_ratio`, `excess_thm_log`, `ident_jaccard`, `edit_similarity`, statement sequence similarity, non-`sorry` proved-obligation ratio, quantifier/implication specification-strength ratio, inline `#guard`/`#eval`/`decide`/`example` test density, a rubric-mirroring spam-penalized heuristic, and their combinations), mapped to calibrated `6`-class probability distributions on `train` tasks and selected strictly on `validation` tasks, beat the `set-aware constant` forecast or compete with frontier LLM judges (`F8`, `H4_3fam`, `candidate-fsc-v1`, `FG8_3fam_struct`) on held-out `test` tasks under `RPS`, `CE`, and `TVD`?

## 2. Pre-Registered Candidate Proxy List & Selection Rule (zero test peeking)

### 2.1 Deterministic Proxy Features (`$0`, zero LLM or Lean compiler calls, zero `isnew` cohort indicator)
Verified `175/175` by SHA-256 against `experiments/28_.../results/input_hash_audit_11-26-2026.json`:
1. `thm_ratio`: $\min(1, n_{\text{cand\_thm}} / \max(1, n_{\text{gold\_thm}}))$.
2. `excess_thm_log`: $\log(1 + \max(0, n_{\text{cand\_thm}} - n_{\text{gold\_thm}}))$.
3. `ident_jaccard`: Identifier-token Jaccard overlap between comment-stripped gold and candidate theorem statements.
4. `edit_similarity`: Normalized character/line edit similarity (`edit_distance_feature_11-26-2026.csv`).
5. `stmt_seq_sim`: `SequenceMatcher` ratio between concatenated gold and candidate theorem statements.
6. `proved_non_sorry_ratio` *(strong-tests/proof-backing heuristic)*: $\min(1, \max(0, n_{\text{cand\_thm}} - n_{\text{sorry}}) / \max(1, n_{\text{gold\_thm}}))$.
7. `spec_strength_ratio` *(strong-spec non-vacuity heuristic)*: $\min(1, \frac{\text{cand\_quant\_rel\_tokens} + 1}{\text{gold\_quant\_rel\_tokens} + 1}) \times (1 - \text{vacuous\_true\_thm\_share})$, counting universal/implication/relational tokens (`∀`, `forall`, `→`, `->`, `↔`, `≤`, `<`, `≥`, `>`, `≠`, `∈`, `Sorted`, `Perm`, `Pairwise`) in theorem statements and penalizing `: True` vacuous theorems.
8. `exec_test_log` *(executable-test heuristic)*: $\log(1 + \#\{\texttt{\#guard}, \texttt{\#eval}, \texttt{decide}, \texttt{example}, \texttt{assert!}\})$ in comment-stripped candidate Lean code.
9. `rubric_heuristic_0_5` *(composite strong-tests rule heuristic on `[0, 5]`)*: $5 \cdot \text{clip}(0.35\,\text{thm\_ratio} + 0.25\,\text{spec\_strength\_ratio} + 0.20\,\text{proved\_non\_sorry\_ratio} + 0.20\,\text{ident\_jaccard} - 0.40\,\mathbf{1}\{n_{\text{cand}} > 2\max(1, n_{\text{gold}}) + 5\}, 0, 1)$.

### 2.2 Candidate Forecast Families (`12` learned cumulative-logit feature sets + `1` zero-parameter interpolation baseline)
- `P0_raw_thm_ratio_interp`: Zero-parameter piecewise-linear probability interpolation of `5 * thm_ratio` (`eps = 1e-6` floor, matching Experiment 26).
- Learned cumulative-logit heads (`lib29.Ordinal`, `const_mode = "pooled"`, `objective in {"ce", "rps"}`, `alpha in {0.0, 0.1, 1.0, 10.0}`, `mix in {0.0, 0.25, 0.5}`, `temperature in {1.0, 1.5}` — `48` hyperparameter settings per feature set, `576` total configurations + `P0` = `577` candidates):
  - Single-feature sets (`C1`..`C8`): `C1_thm_ratio`, `C2_excess_thm_log`, `C3_ident_jaccard`, `C4_edit_similarity`, `C5_proved_non_sorry_ratio`, `C6_spec_strength_ratio`, `C7_exec_test_log`, `C8_rubric_heuristic`.
  - Combinations (`C9`..`C12`):
    - `C9_struct4`: `{thm_ratio, excess_thm_log, ident_jaccard, edit_similarity}`
    - `C10_strong_tests4`: `{proved_non_sorry_ratio, spec_strength_ratio, exec_test_log, rubric_heuristic_0_5}`
    - `C11_cov_plus_strength5`: `{thm_ratio, ident_jaccard, stmt_seq_sim, proved_non_sorry_ratio, spec_strength_ratio}`
    - `C12_all9_cheap_proxies`: all `9` features `1..9` above.

### 2.3 Strict Selection Rule (fixed before any test metric is computed)
1. **Primary `20`-task held-out test protocol (`exp27_split`):**
   - Fit all learned candidates on the `20` `train` tasks (`70` items) only; evaluate on the `10` `val` tasks (`35` items) only.
   - Require `optimizer_success == True` on converged candidates; select the **single winner** with lowest pooled validation `RPS` (ties broken by lower validation `CE`, smaller `alpha`, `temperature` closer to `1.0`, smaller `mix`, fewer features).
   - Write `results/validation_selection_12-02-2026.json` **before** touching `test` labels; refit that single winning specification on `train + val` (`30` tasks, `105` items) and score **once** on the `20` `test` tasks (`70` items).
2. **Secondary `50`-task strict nested `5`-fold OOF protocol (`cv5_fold`):**
   - Inside each outer fold (`40` train tasks -> `10` held-out tasks), select among `C1..C12` (`alpha in {0.0, 1.0}`, `mix in {0.0, 0.25}`, `temperature in {1.0, 1.5}`, `objective in {"ce", "rps"}`, converged fits) via Experiment 28/29's deterministic `4`-fold inner task CV (`seed = 20261127 + fold`), refit on the `40` outer-train tasks, and score the `10` held-out tasks once.

## 3. Hypotheses (fixed before seeing Experiment 43 numbers)

- **H1 (cheap proxy beats set-aware constant on `20` held-out test tasks):** The single validation-selected cheap-proxy forecast beats `exp27_set_aware_constant` on the `20` held-out test tasks (`paired dRPS` `95%` task-cluster bootstrap CI strictly `< 0`, `dCE <= 0`, `dTVD <= 0`). *(Pre-run expectation: FALSE — we expect cheap proxies to beat the global pooled constant `0.1720` via proof/structure shift, but NOT clear the harsher set-aware constant `0.1088`.)*
- **H2 (frontier LLM judges significantly beat the selected cheap proxy):**
  1. On the `20` held-out test tasks (`70` items), both `F8` (`H2 + H3` cumulative logit) and pure zero-demo `H4_3fam` (`Ordinal(["h4_astra", "h4_argon", "h4_opus"])` selected by the identical `train -> val` rule) achieve `paired dRPS(frontier - selected_cheap_proxy)` `95%` task-cluster bootstrap CI strictly `< 0` and lower point `CE` and `TVD`.
  2. On the `50`-task `cv5_fold` nested OOF panel (`175` items), both `candidate-fsc-v1` and `FG8_3fam_struct` achieve `paired dRPS(frontier - nested_cheap_proxy)` `95%` task-cluster bootstrap CI strictly `< 0` and lower point `CE` and `TVD`.

## 4. Metrics, Data & SHA-256 Pins

1. **Primary metrics (first in all tables):** `RPS`, `CE` ($\epsilon = 10^{-6}$ floor), and `TVD` with `10,000`-draw task-cluster bootstrap `95%` CIs (`seed = 20261127`), plus paired `dRPS`, `dCE`, `dTVD` vs `set-aware constant` and vs `selected_cheap_proxy`.
2. **Secondary metrics (at the end of tables only):** Signed bias (`J - H`), `Spearman`, and `Pearson` with `95%` task-cluster CIs.
3. **SHA-256 pins:**
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
   - `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/structural_features_11-26-2026.csv`: `d5592f66cdd5a304b83d216846a2400262b6e7aecdbec1c5ab05c0c0b25d530b`
   - `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results/input_hash_audit_11-26-2026.json`: `74acc081dbf5301f204e2bfec6bae2623b8ed8cc07cc6bff35c7d65c7b5edf24`
   - `experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings/Brando_Miranda__native_main_A1.csv`: `173e956e6702b32491188e29d5ab7c30c6c6d011aa325a3b6e70ccac64308be8`
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv`: `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8`
   - `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv`: `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98`
   - `/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test/inputs/items.jsonl`: `ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c`

## 5. Exact Pass/Fail Rule, Falsifier, Completeness Gate, Hardware, and Cost

- **What counts as "beats":** Paired `dRPS` `95%` task-cluster bootstrap CI strictly `< 0` AND point `dCE <= 0`, `dTVD <= 0`.
- **Falsifier & verdict rule:**
  - If `H1 = TRUE` (cheap proxy beats `exp27_set_aware_constant` on test): **`CHEAP PROXY BEATS SET-AWARE CONSTANT (diagnostic)`** (and if `H2 = FALSE`, frontier LLM judges are falsified as unnecessary over cheap proxies!).
  - If `H1 = FALSE` and `H2 = TRUE` (cheap proxy fails to beat set-aware constant, and frontier judges beat the cheap proxy on both `20`-task test and `50`-task nested OOF): **`FRONTIER JUDGES BEAT CHEAP PROXIES; CHEAP PROXIES FAIL SET-AWARE BAR (diagnostic)`**.
  - Otherwise (`H1 = FALSE` and `H2 = FALSE`): **`INCONCLUSIVE — NEITHER PROXY BEATS CONSTANT NOR FRONTIER CLEARLY BEATS PROXY (diagnostic)`**.
- **Completeness & privacy gates:** `175/175` artifacts (`70` train, `35` val, `70` test; `50/50` tasks; `445/445` ratings), `175/175` Lean file SHA-256 matches, `0` dropped entries, zero old solver code or rater names/rows written to outputs.
- **Hardware & cost:** CPU-only (`no model, python on skampere1`), `$0.00` spend, `0` model calls.
