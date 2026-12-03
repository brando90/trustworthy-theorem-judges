# Experiment 41: Rating-budget learning curve and variance decomposition on 100 new outputs (12-02-2026)

**Doc link:** `experiments/41_rating_budget_learning_curve_tasks_vs_raters_on_100_new_outputs_start_02Dec2026/README.md`

**TLDR:** **Diagnostic, not confirmation** (`$0.00`, `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `no DT`, not Lean-checked proofs). Subsamples ratings per file ($r \in \{1, 2, 3, 4\text{ (= all)}\}$) and tasks ($m \in \{10, 15, 20, 25\}$) on the `100` new frontier artifacts (`250` `DEV_HISTORY_445` ratings + `254` `11-30` check) and decomposes `dRPS` variance across tasks, candidates, and raters. Strict pre-registered verdict: **`FAIL — RATER DEPTH MATERIALLY NARROWS CI (diagnostic)`** because `H1` Clause A (`width(m=25,r=2) / width(m=10,r=2) = 0.7131`) missed `<= 0.7000` by `+0.0131` (whereas at `r=4 (all)` it is `0.6697`, `-33.0%`). Substantively, **more tasks dominate**: finite-rater sampling noise is only **`7.07%`** (`candidate-fsc-v1`) and **`6.02%`** (`FG8_3fam_struct`) of task-mean `dRPS` variance (`H2 = TRUE`), increasing `r = 1 -> all` at `m = 25` shrinks `dRPS` width by only `4.76%` (`0.0425 -> 0.0405`, `r = 2 -> all` by `0.13%`), and even $r \to \infty$ raters per file multiplies width by `0.9640x`.

## Files

- [PREREG.md](PREREG.md): Pre-registration written before tests, scripts, and execution.
- [results.md](results.md): Full learning-curve and variance-decomposition report (`RPS`, `CE`, `TVD` primary; correlations secondary; source-file appendix).
- [scripts/run_exp41_learning_curve.py](scripts/run_exp41_learning_curve.py) & [tests/test_exp41_learning_curve.py](tests/test_exp41_learning_curve.py): Reproducible CPU script and unit tests.
- [results/](results/): `exp41_learning_curve_12-02-2026.json`, `exp41_learning_curve_grid_12-02-2026.csv`, `exp41_variance_decomposition_12-02-2026.csv`, and `fig_exp41_learning_curve.png` (`ax.grid(True)`).
- LaTeX report fragment: [../../latex/results/41_rating_budget_learning_curve_tasks_vs_raters.tex](../../latex/results/41_rating_budget_learning_curve_tasks_vs_raters.tex).

## Reproduce (`$0.00`, CPU only)

```bash
unset OPENAI_API_KEY ANTHROPIC_API_KEY GEMINI_API_KEY XAI_API_KEY
python3 -m unittest discover -v -s experiments/41_rating_budget_learning_curve_tasks_vs_raters_on_100_new_outputs_start_02Dec2026/tests
python3 experiments/41_rating_budget_learning_curve_tasks_vs_raters_on_100_new_outputs_start_02Dec2026/scripts/run_exp41_learning_curve.py
```
