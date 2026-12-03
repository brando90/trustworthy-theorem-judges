# Stage 1 Completion Manifest (`12-01-2026`)

**Orchestrator:** `Claude Opus 4.6 (thinking)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker).
**CPU Execution Provenance:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `$0.00` API spend, API keys unset, `0` model calls run in Stage 1, `0` commits made, `.gitignore` / `paper_latex/` / `sealed/` untouched).

## One-Line Results of Each Stage 1 CPU Run

- **Job 0 (`plan/answer_item2.md`):** Confirmed in `10` lines (`no model, python on skampere1`) that `"0.6/0.8/0.8"` is the old `H2` judge's train/val/test Spearman (`0.6400/0.8800/0.8257`, test `RPS 0.1954` vs `0.1836` constant, `+0.1811` `[0,1]` bias), pooling cuts `RPS` interval width to `0.60x–0.64x` while two cohort constants alone reach `r = 0.6557` / `rho = 0.6594`, held-out `Exp 27` stays `promising, not works` (`-0.035 [-0.076, +0.002]` at `247` ratings; `-0.0344 [-0.0755, +0.0029]` at `254`), and `DEV_HISTORY_445` (`candidate-fsc-v1` `RPS 0.0684` vs `0.1186`) is diagnostic only (`docs/EXAMINER_NOTE_11-25-2026.md:7`, correcting `plan/input_state.md:10` blank line `6`).
- **Exp 35 / N1 (`experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/`):** **PASS (diagnostic, not confirmation; `no model, python on skampere1`, no DT, not Lean-checked proofs)** — binary set identity alone reproduces `85.93%` (`0.6656/0.7746`) of `candidate-fsc-v1` `50`-task pooled Spearman and `89.27%` (`0.7821/0.8762`) of `F8` `20`-task test Spearman, `50.10% [31.73%, 69.12%]` of `candidate-fsc-v1` pooled Pearson covariance (`r = 0.8985 = 0.4502 between + 0.4483 within`) is between-cohort shift while within-cohort Spearman excludes `0` on both `old` (`0.7937`) and `new` (`0.3830`), and pooled Spearman inverts `6/15` judge pairs vs `RPS` (ranking `candidate-fsc-v1` `#6/6` on Spearman despite `#2/6` on `RPS`, `0.0684` vs `0.1186`).
- **Exp 36 / N2 (`experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/`):** **FAIL (diagnostic, not confirmation; `no model, python on skampere1`, no DT, not Lean-checked proofs, zero post-hoc retuning)** — all three strict `H`-disjoint 5-fold refits beat the LOTO constant (`Train T08 -> Test T05` `-0.0302 [-0.0577, -0.0054]`, `Train T05 -> Test T08` `-0.0185 [-0.0367, -0.0001]`, `Train {T05,T08} -> Rest` `-0.0294 [-0.0572, -0.0082]`) and `candidate-fsc-v1` (`0.0546` on `T05`, `0.0302` on `T08`) beats one-hot human-vs-human `T08 vs T05` (`0.0700` live / `0.0760` Exp 26), but fixed `candidate-fsc-v1` against `T08`'s high-ceiling LOTO constant (`0.0481`) has `dRPS = -0.0179 [-0.0407, +0.0014]`, missing `< 0` by `+0.0014` (`FG8_3fam_struct` reaches `-0.0247 [-0.0479, -0.0047]`).
- **Exp 37 / N4 (`experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/`):** **PASS (diagnostic, exploratory, not confirmation; `no model, python on skampere1`, no DT, not Lean-checked proofs)** — on the rating-value-free `New_Top25_Hard` stratum (`11` tasks, `25` items, `21/61 = 34.43%` fives from Exp 30 ranks `1..25`), `candidate-fsc-v1` achieves `RPS 0.0834` vs `0.1627` set-aware constant (`dRPS = -0.0793 [-0.1357, -0.0243]`, `dCE = -0.718`, `dTVD = -0.136`; `FG8_3fam_struct` `0.0567`, `dRPS = -0.1061`), vs `-0.0075` on `New_Bottom25_Ceiling` (`66/70 = 94.29%` fives, `RPS 0.0150`), while its difference against an oracle within-stratum constant (`0.1248`) is `-0.0413 [-0.0849, +0.0066]`.

## Complete List of Files Created / Updated in Stage 1

### `plan/` (Job 0, Job 2 Helpers, Job 3 Plan & Unapplied Paper Patch)
1. `plan/answer_item2.md` *(created — 10 lines, `<= 15` limit)*
2. `plan/helpers/h3.md` *(created — cold-runnable helper prompt for Experiment 38 / N3; pins verified 225-request SHA-256 `d21eade7...`)*
3. `plan/helpers/h5a.md` *(created — cold-runnable helper prompt for Experiment 39 / N5 Part A)*
4. `plan/plan.md` *(created — input_state audit, ranked Stage 1/2 plan with lanes/wall-times/model+effort+harness suggestions, QA checklist, sibling-repo boundaries, and paper patch breakdown)*
5. `plan/patch_paper_updates.diff` *(created, NOT applied — 160-line unified diff across 7 files in `paper_latex/ICML_2027_Trustworthy_Judges/`, `git apply --check` clean)*
6. `plan/STAGE1_DONE.md` *(created — this completion manifest)*

### Experiment 35 / N1 (`experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/`)
7. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/PREREG.md`
8. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/scripts/run_n1_decomposition.py`
9. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/tests/test_n1_decomposition.py`
10. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/results/n1_decomposition_12-01-2026.json`
11. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/results/n1_summary_table_12-01-2026.csv`
12. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/results/fig_n1_between_vs_within.png`
13. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/results.md`
14. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/README.md`
15. `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/35_between_vs_within_cohort_correlation_decomposition.tex`

### Experiment 36 / N2 (`experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/`)
16. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/PREREG.md`
17. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/scripts/run_n2_rater_disjoint.py`
18. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/tests/test_n2_rater_disjoint.py`
19. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results/n2_rater_disjoint_12-01-2026.json`
20. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results/n2_summary_table_12-01-2026.csv`
21. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results/fig_n2_rater_disjoint.png`
22. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results.md`
23. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/README.md`
24. `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/36_per_rater_and_leave_rater_out_diagnostic.tex`

### Experiment 37 / N4 (`experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/`)
25. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/PREREG.md`
26. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/scripts/run_n4_hard_stratum.py`
27. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/tests/test_n4_hard_stratum.py`
28. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/results/n4_hard_stratum_12-01-2026.json`
29. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/results/n4_summary_table_12-01-2026.csv`
30. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/results/fig_n4_hard_vs_ceiling.png`
31. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/results.md`
32. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/README.md`
33. `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/37_hard_non_ceiling_stratum_diagnostic.tex`

### Experiment 38 / N3 (`experiments/38_rerun_h2_astra_and_opus_on_75_old_outputs_in_cli_harnesses_start_01Dec2026/`)
34. `experiments/38_rerun_h2_astra_and_opus_on_75_old_outputs_in_cli_harnesses_start_01Dec2026/PREREG.md`
35. `experiments/38_rerun_h2_astra_and_opus_on_75_old_outputs_in_cli_harnesses_start_01Dec2026/README.md`

### Experiment 39 / N5 Part A (`experiments/39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/`)
36. `experiments/39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/PREREG.md`
37. `experiments/39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/README.md`

### Experiment Index (`experiments/README.md`)
38. `experiments/README.md` *(updated — added index rows for Experiments 35–39 and linked `RESULTS_11-30-2026.md` on Experiment 27)*
