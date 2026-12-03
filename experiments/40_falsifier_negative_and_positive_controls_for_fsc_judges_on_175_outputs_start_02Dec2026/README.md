# Experiment 40: Negative and positive controls (falsifier) for `candidate-fsc-v1` and `FG8_3fam_struct` on 175 outputs (12-02-2026)

**Doc link:** `experiments/40_falsifier_negative_and_positive_controls_for_fsc_judges_on_175_outputs_start_02Dec2026/README.md`

**TLDR:** **Diagnostic, not confirmation** (`$0.00`, `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `no DT`, not Lean-checked proofs). Tests `candidate-fsc-v1` and `FG8_3fam_struct` against `foldwise_set_aware_constant` under three `10,000`-draw negative-control null distributions (`NC1` shuffled forecasts within task, `NC2` permuted rater labels, `NC3` shuffled labels across tasks) plus an out-of-fold human-mean positive control (`PC1`). Both judges pass all three falsifiers on `pooled`, `old`, and `new` (`NC1` pooled `dRPS`: `candidate-fsc-v1` `-0.0502` vs null `95%` band `[-0.0396, -0.0229]`, `FG8_3fam_struct` `-0.0501` vs `[-0.0366, -0.0171]`, both `p_null = 0.0001`), while revealing that `85.9%` of the new-set gain (`-0.0244 / -0.0283`) is within-task candidate separation versus `17.8%` (`-0.0141 / -0.0794`) on the old set. Verdict: **`PASS (diagnostic)`**.

## Files

- [PREREG.md](PREREG.md): Pre-registration committed to disk before tests, scripts, and execution.
- [results.md](results.md): Full diagnostic report (`RPS`, `CE`, `TVD` primary; correlations secondary; source-file appendix).
- [scripts/run_exp40_falsifier.py](scripts/run_exp40_falsifier.py) & [tests/test_exp40_falsifier.py](tests/test_exp40_falsifier.py): Reproducible CPU script and unit tests.
- [results/](results/): `exp40_falsifier_12-02-2026.json`, `exp40_summary_table_12-02-2026.csv`, `exp40_null_bands_12-02-2026.csv`, and `fig_exp40_falsifier_controls.png` (`ax.grid(True)`).
- LaTeX report fragment: [../../latex/results/40_falsifier_negative_and_positive_controls.tex](../../latex/results/40_falsifier_negative_and_positive_controls.tex).

## Reproduce (`$0.00`, CPU only)

```bash
unset OPENAI_API_KEY ANTHROPIC_API_KEY GEMINI_API_KEY XAI_API_KEY
python3 -m unittest discover -v -s experiments/40_falsifier_negative_and_positive_controls_for_fsc_judges_on_175_outputs_start_02Dec2026/tests
python3 experiments/40_falsifier_negative_and_positive_controls_for_fsc_judges_on_175_outputs_start_02Dec2026/scripts/run_exp40_falsifier.py
```
