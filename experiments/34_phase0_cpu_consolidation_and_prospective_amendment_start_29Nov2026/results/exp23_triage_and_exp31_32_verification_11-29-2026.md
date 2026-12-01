# Experiment 23 triage and Experiment 31/32 artifact verification (11-29-2026)

**HEAD:** `418443bb0428159ee419c7f475cfe9710a398a49`

## Git ancestry

| Commit | Full SHA | Ancestor of HEAD |
| --- | --- | --- |
| `009a492` | `009a49226ed096706c8c73c29607fe751a3abd03` | True |
| `d2dc60c` | `d2dc60cd0180d43a215939aca496966ec2d805ed` | True |
| `0235691` | `023569179680bbcdf8a710369ed0f466704620d4` | True |

All three requested commits are ancestors of HEAD: **True**.

## Experiment 31 / 32 files

| Path | Exists | Size |
| --- | --- | ---: |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/README.md` | True | 10981 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/results.md` | True | 5251 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/sources/README.md` | True | 831 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/sources/autumn_Research_2025-2.pdf` | True | 1812340 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/sources/Abstract-Prover-MATH-AI-Neurips.docx` | True | 8718 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/sources/2025-09-25_abstract_sharing_notice.txt` | True | 483 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/sources/2026-10-15_request.txt` | True | 608 |
| `experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/sources/2026-10-16_reply_with_report.txt` | True | 1197 |
| `experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/README.md` | True | 990 |
| `experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/results.md` | True | 5543 |
| `experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/results/old_cohort_bias_11-29-2026.json` | True | 8508 |
| `experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/scripts/analyze_old_cohort_bias.py` | True | 10017 |
| `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/per_artifact_predictions.csv` | True | 57235 |
| `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/CANDIDATE.json` | True | 1211 |
| `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/results/nested_oof_11-27-2026.json` | True | 9534 |

Experiment 31 PDF valid: **True** (header True, size 1812340).

## Experiment 32 recomputation (read-only)

- Recomputed old-cohort bias: +0.186.
- Matches published +0.186 to 3 decimal places: **True**.
- Recomputed 95% task-cluster CI: [-0.096, +0.442]. Includes 0: **True**.
- Experiment 32 files overwritten: **False**.

## Experiment 23 triage

- VB256 inputs: 256 tasks, 256 gold, 256 Python sources, complete=True.
- Drawn sample lists in the committed manifest: llm_sample=30, shadow=8, industry extension=4.
- Per-task kernel flags in the manifest: False.
- Gate/judge/variant output directories missing: expt_v2_vb256/results, expt_v2_vb256/candidates, expt_v2_vb256/variants, expt_v2_vb256/gate.
- TinyVeriBench-256 results present: **True**.
- results.md still marked RUNNING: **True** (**Last updated:** 11-19-2026 15:50 PST).

STALLED_INCOMPLETE: VB256 inputs and the drawn 30/8/4 sample lists are in the committed tree, but no gate CSVs, LLM variant files, judge scores, or analysis outputs landed under expt_v2_vb256. results.md is still dated 11-19-2026 and marked RUNNING. TinyVeriBench-256 (expt_v1) results are present and complete. Experiment 23 cannot be closed from these local files alone.

## Privacy scan of new Experiment 34 files

Scanned 14 files. Findings: 0. Clean: **True**.

No rater names, raw private rating tables, or credential-like strings were found in the new Experiment 34 files.

**TLDR-end:** [ttj: exp 34 phase 0 verify] Experiment 31/32 artifacts exist and the requested commits are on HEAD; Experiment 23's VB256 run is stalled without committed outputs; Experiment 34 files were privacy-scanned.
