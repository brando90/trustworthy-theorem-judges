# Experiment 35: Decompose pooled judge correlations between and within the 50 old and new tasks (12-01-2026)

**Doc link:** `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/README.md`

**TLDR:** **Diagnostic, not confirmation** (`$0.00`, `no model, python on skampere1`, `no DT`, not Lean-checked proofs). Decomposes pooled correlations on `DEV_HISTORY_445` (`50` tasks, `175` artifacts, `445` ratings) and the `20`-task held-out test (`250`- and `254`-rating snapshots). Pure set identity reproduces `85.93%` of `candidate-fsc-v1`'s pooled Spearman (`0.6656 / 0.7746`) and `89.27%` of `F8`'s test Spearman (`0.7821 / 0.8762`), between-cohort shift drives `50.10%` of `candidate-fsc-v1`'s pooled Pearson covariance, and pooled Spearman inverts `6` of `15` judge pairs relative to `RPS` (putting `candidate-fsc-v1` `#6/6` on Spearman vs `#2/6` on `RPS`). Verdict: `PASS (diagnostic)`.

## Files

- [PREREG.md](PREREG.md): Pre-registration written before scripts or execution.
- [results.md](results.md): Full diagnostic report (`RPS`, `CE`, `TVD` first; correlations secondary).
- [35_between_vs_within_cohort_correlation_decomposition.tex](35_between_vs_within_cohort_correlation_decomposition.tex): Short LaTeX result fragment (no rater names or rater-level rows).
- [scripts/run_n1_decomposition.py](scripts/run_n1_decomposition.py) & [tests/test_n1_decomposition.py](tests/test_n1_decomposition.py): Reproducible CPU analyzer and unit tests.
- [results/](results/): `n1_decomposition_12-01-2026.json`, `n1_summary_table_12-01-2026.csv`, and `fig_n1_between_vs_within.png` (`ax.grid(True)`).

## Reproduce (`$0.00`, CPU only)

```bash
python3 -m unittest discover -v -s experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/tests
python3 experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/scripts/run_n1_decomposition.py
```
