# Experiment 36: Rater-disjoint diagnostic per rater and under leave-rater-out refits on the 100 new outputs (12-01-2026)

**Doc link:** `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/README.md`

**TLDR:** **Diagnostic, not confirmation** (`$0.00`, `no model, python on skampere1`, `no DT`, not Lean-checked proofs; roster IDs only, zero rater names or rater-level rows). Evaluates `candidate-fsc-v1` and Phase 0 judges on single-rater slices (`T05`, `T08`, `T12`, `T06`, `Rest`) and strict `H`-disjoint 5-fold refits (`Train T08 -> Test T05`, `Train T05 -> Test T08`, `Train {T05,T08} -> Rest`). Pre-registered verdict: **`FAIL (diagnostic)`** because fixed `candidate-fsc-v1` vs `T08`'s own LOTO constant has `dRPS = -0.0179 [-0.0407, +0.0014]` (grazing `0` by `+0.0014`), even though `H2` passes (`RPS 0.0546` and `0.0302` beat one-hot human-vs-human `0.0700`) and all three `H`-disjoint refits have 95% CIs strictly `< 0` (`-0.0302`, `-0.0185`, `-0.0294`).

## Files

- [PREREG.md](PREREG.md): Pre-registration written before scripts or execution.
- [results.md](results.md): Full report with `33`-sheet completeness ledger (`RPS`, `CE`, `TVD` first).
- [36_per_rater_and_leave_rater_out_diagnostic.tex](36_per_rater_and_leave_rater_out_diagnostic.tex): Short LaTeX fragment (target-slice summaries only; no rater names or rater-level rows).
- [scripts/run_n2_rater_disjoint.py](scripts/run_n2_rater_disjoint.py) & [tests/test_n2_rater_disjoint.py](tests/test_n2_rater_disjoint.py): Reproducible CPU analyzer, fail-closed privacy scanner, and unit tests.
- [results/](results/): `n2_rater_disjoint_12-01-2026.json`, `n2_summary_table_12-01-2026.csv`, and `fig_n2_rater_disjoint.png` (`ax.grid(True)`).

## Reproduce (`$0.00`, CPU only)

```bash
python3 -m unittest discover -v -s experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/tests
python3 experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/scripts/run_n2_rater_disjoint.py
```
