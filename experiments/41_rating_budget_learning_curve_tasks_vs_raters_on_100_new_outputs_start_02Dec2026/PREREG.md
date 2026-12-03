# Pre-registration: Rating-budget learning curve and hierarchical variance decomposition on 100 new outputs (12-02-2026)

**Doc link:** `experiments/41_rating_budget_learning_curve_tasks_vs_raters_on_100_new_outputs_start_02Dec2026/PREREG.md`

**Dated:** 12-02-2026, written before any test or script for Experiment 41 was created or executed.
**Owner:** Brando Miranda. **Orchestrated by:** `Gemini 4 Carbon (High)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker). **Execution harness:** CPU-only (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`).
**Status & scope:** **Diagnostic, not confirmation.** Evaluates the `100` new-cohort frontier outputs (`25` tasks $\times 4$ candidate files, `250` ratings in `DEV_HISTORY_445`, plus `254`-rating `11-30` sensitivity) under `experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` (`no DT`, not Lean-checked proofs).

## 1. Question

When evaluating `candidate-fsc-v1` and `FG8_3fam_struct` against `foldwise_set_aware_constant` on the `100` new-cohort artifacts (`25` tasks, `2` to `4` ratings per file), how does the `95%` task-cluster bootstrap interval width of `dRPS`, `dCE`, and `dTVD` scale as we subsample **ratings per file** ($r \in \{1, 2, 3, 4\text{ (= all available)}\}$) versus **tasks** ($m \in \{10, 15, 20, 25\}$, task-level resampling without replacement), and what fraction of evaluation variance comes from **between-task** heterogeneity, **candidate-within-task** heterogeneity, and **within-file rater** sampling noise? Does more new data help, and which kind—more raters per file or more tasks?

## 2. Subsampling Design, Exact Variance Decomposition, and Hypotheses

### 2.1 Two Subsampling Tracks (`250` Monte Carlo subsample replicates per grid configuration, each scored with a full `10,000`-draw task-cluster bootstrap; `seed = 20261127`)
1. **Track A (All `100` new files across `25` tasks — capped per-file rating depth $r \in \{1, 2, 3, 4\text{ (all)}\}$ $\times$ task count $m \in \{10, 15, 20, 25\}$):**
   - On `DEV_HISTORY_445` (`250` new ratings), `52` files have `2` ratings, `46` have `3`, and `2` have `4` (`100` files total at $r=1$ -> `100` ratings; $r=2$ -> `200` ratings; $r=3$ -> `248` ratings; $r=4\text{ (all)}$ -> `250` ratings; plus `11-30` `254`-rating sensitivity check at $m=25$).
   - For each $(m, r)$, draw `250` independent replicates (sampling $m$ of `25` tasks without replacement and $\min(r, n_i)$ ratings per file without replacement; at $m=25, r=\text{all}$ there is a single exact full dataset scored with `10,000` task-cluster bootstrap draws). For each replicate, compute `10,000`-draw task-cluster bootstrap `95%` percentile intervals (`2.5%` to `97.5%`) and report mean/median `95%` CI width, SD of the point estimate across replicates, and fraction of replicates with `95%` upper bound `< 0` for `dRPS`, `dCE`, and `dTVD`.
2. **Track B (Uniform-depth subcohort of files with $\ge 3$ ratings, $r \in \{1, 2, 3\}$ exact without-replacement depth):**
   - Restrict to the `48` new files that have $\ge 3$ ratings (`146` ratings across their tasks) so $r = 1 \to 2 \to 3$ adds a genuine rating on `100%` of evaluated files; explicitly report the `2` files with $r = 4$ (`2` tasks, below the `< 5`-task standalone bootstrap gate, reported descriptively and never dropped silently).

### 2.2 Exact Hierarchical Variance Decomposition (`between-task` vs `within-task` vs `within-file rater`)
Because $\Delta\text{RPS}(P_{ti}, Q_{ti}, Q^{\text{const}}_{ti})$ and $\Delta\text{CE}(P_{ti}, Q_{ti}, Q^{\text{const}}_{ti})$ are exact affine linear averages of single-rating score differences $\delta_{tij}$ ($j = 1,\dots,n_{ti}$), we compute:
1. **Two-level item ANOVA (`25` tasks $\times K = 4$ files/task = `100` files):**
   $$\text{MSB}_{\text{task}} = \frac{K}{T-1}\sum_{t=1}^T (\bar{d}_{t.} - \bar{d}_{..})^2, \qquad \text{MSW}_{\text{within\_task}} = \frac{1}{T(K-1)}\sum_{t=1}^T \sum_{i=1}^K (d_{ti} - \bar{d}_{t.})^2,$$
   decomposing total item variance into observed between-task $\hat{\sigma}^2_{\text{between\_task}} = \frac{\text{MSB}_{\text{task}} - \text{MSW}_{\text{within\_task}}}{K}$ and observed within-task $\hat{\sigma}^2_{\text{within\_task}} = \text{MSW}_{\text{within\_task}}$.
2. **Three-level separation of finite-rater noise (`within-file rater` vs true `candidate-within-task` vs `between-task`):**
   From per-file unbiased rater variance $s^2_{\text{rater},ti} = \frac{1}{n_{ti}-1}\sum_{j=1}^{n_{ti}}(\delta_{tij} - d_{ti})^2$, compute mean rater-sampling noise per file $\bar{v}_{\text{rater}} = \frac{1}{TK}\sum_{t,i} \frac{s^2_{\text{rater},ti}}{n_{ti}}$ and per task mean $\bar{v}_{\text{rater}} / K$, separating $\text{Var}(\bar{d}_{t.}) = \frac{\text{MSB}_{\text{task}}}{K}$ into:
   - True task-level + true candidate/4 component $\text{Var}(\bar{d}_{t.}(\infty)) = \text{Var}(\bar{d}_{t.}) - \frac{\bar{v}_{\text{rater}}}{K}$ (irreducible by adding more raters to the same `25` tasks), and
   - Finite-rater noise share $S_{\text{rater}} = \frac{\bar{v}_{\text{rater}} / K}{\text{Var}(\bar{d}_{t.})}$.

### 2.3 Hypotheses (fixed before seeing Experiment 41 numbers)
- **H1 (tasks shrink `dRPS` interval width strongly; extra raters per file barely move it):** For `candidate-fsc-v1` on Track A (`100` new files), expanding tasks from $m = 10$ to $m = 25$ at fixed $r = 2$ shrinks mean `dRPS` `95%` CI width by at least `30%` (`width(25, r=2) / width(10, r=2) <= 0.70`), whereas expanding raters from $r = 1$ to $r = 4\text{ (all)}$ at fixed $m = 25$ shrinks `dRPS` `95%` CI width by less than `15%` (`width(25, all) / width(25, r=1) > 0.85`).
- **H2 (finite-rater noise is `< 15%` of task-mean `dRPS` variance):** Under the three-level decomposition on the `25` new tasks (`250` ratings), the finite-rater sampling share $S_{\text{rater}}$ of task-mean `dRPS` variance is `< 0.15` (`15%`) for both `candidate-fsc-v1` and `FG8_3fam_struct` (implying even $r \to \infty$ raters per file on the same `25` tasks shrinks `95%` CI width by `< 8%`).
- **H3 (`dTVD` exhibits finite-rater discretization shift while `dRPS` and `dCE` are linear/unbiased in $r$):** On Track A at $m = 25$, $| \mathbb{E}[\text{dRPS}(r=1)] - \text{dRPS}(r=2\text{ or all}) | \le 0.002$, whereas `dTVD` moves noticeably between $r = 1$ and $r = 2$ (`|mean dTVD(r=1) - mean dTVD(r=2)| >= 0.01`).

## 3. Metrics, Data & SHA-256 Pins

1. **Primary metrics (first in all tables):** `RPS`, `CE`, `TVD`, paired `dRPS`, `dCE`, `dTVD` vs `foldwise_set_aware_constant`, and their `95%` task-cluster bootstrap interval widths.
2. **Secondary metrics (at the end of baseline tables only, never headline):** `Spearman` and `Pearson` with `95%` task-cluster bootstrap intervals.
3. **SHA-256 pins:**
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
   - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv`: `a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8`
   - `experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv`: `dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98`
   - `experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026/human_ratings_new_11-24-2026.csv`: `cf1b57ac83279c517ba0722a89d8b5d4977d50abe46d3adc1d63b35ba3f72ee8`

## 4. Exact Pass/Fail Rule, Falsifier, What Counts as "Beats", Completeness Gate, Hardware, and Cost

- **Resampling:** Task-cluster bootstrap (`10,000` draws per replicate, `seed = 20261127`).
- **What counts as "beats":** Paired `dRPS` `95%` task-cluster bootstrap CI strictly `< 0` and point `dCE <= 0`, `dTVD <= 0`.
- **Falsifier & pass/fail rule:**
  - **Falsifier:** If `width(25, all) / width(25, r=1) <= 0.85` OR $S_{\text{rater}} \ge 0.15$, then extra raters per file on existing tasks *do* materially narrow `dRPS` uncertainty, falsifying the task-bottleneck hypothesis (`H1`/`H2`).
  - **Verdict:** **`PASS — MORE TASKS DOMINATE (diagnostic)`** if both `H1` and `H2` hold and `100/100` completeness passes; otherwise **`FAIL — RATER DEPTH MATERIALLY NARROWS CI (diagnostic)`**, reported plainly with zero retuning (`H3` reported alongside as a secondary metric-form check).
- **Completeness gate:** `100/100` new artifacts (`25/25` tasks, `250/250` `DEV_HISTORY_445` ratings + `254/254` `11-30` check), explicit accounting of file counts at $n_i = 2, 3, 4$, `0` silently dropped entries, zero rater names or `(rater_id, item_id)` rows.
- **Hardware & cost:** CPU-only (`no model, python on skampere1`), `$0.00` spend, `0` model calls.
