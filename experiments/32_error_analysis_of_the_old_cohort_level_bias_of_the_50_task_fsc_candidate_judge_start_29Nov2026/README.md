# Error analysis of the old-cohort residual of candidate-fsc-v1

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/README.md>

**TLDR:** The hypothesis that the old cohort is a stable $+0.186$ too high, and that this level bias is the remaining error, is **false**. The point estimate is real. The task-bootstrap interval includes 0, and removing the shift barely changes ranked probability score.

## Links

- Full report: [results.md](results.md)
- Frozen forecasts: [experiment 29 candidate](../29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/candidate_judge_v1/CANDIDATE.json)
- Script: [scripts/analyze_old_cohort_bias.py](scripts/analyze_old_cohort_bias.py)

```bash
python3 scripts/analyze_old_cohort_bias.py
```

No new model call. The script reads the frozen per-artifact forecasts and does not refit the judge.
