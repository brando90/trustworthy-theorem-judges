# Experiment 37: Evaluate FSC judges on the hard non-ceiling stratum of the 175 outputs chosen without ratings (12-01-2026)

**Doc link:** `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/README.md`

**TLDR:** **Diagnostic, not confirmation (exploratory small-stratum check)** (`$0.00`, `no model, python on skampere1`, `no DT`, not Lean-checked proofs). Stratifies the `100` new artifacts via Experiment 30's rating-value-free six-judge rank score (`Top-25`, `Mid-50`, `Bottom-25`) and the `75` old artifacts via `H3`-free 5-judge uncertainty tertiles. On `New Top-25` (`11` tasks, `25` items, `21/61 = 34.4%` fives), `candidate-fsc-v1` beats `foldwise_set_aware_constant` (`RPS 0.0834` vs `0.1627`, `dRPS = -0.0793 [-0.1357, -0.0243]`, `FG8_3fam_struct` `0.0567`), `10.6x` larger than on `New Bottom-25` (`66/70 = 94.3%` fives, `dRPS = -0.0075`). Verdict: `PASS (diagnostic, exploratory)`.

## Files

- [PREREG.md](PREREG.md): Pre-registration written before scripts or execution.
- [results.md](results.md): Full stratified evaluation (`RPS`, `CE`, `TVD` first, plus oracle within-stratum constant reference).
- [37_hard_non_ceiling_stratum_diagnostic.tex](37_hard_non_ceiling_stratum_diagnostic.tex): Short LaTeX fragment (no rater names or rater-level rows).
- [scripts/run_n4_hard_stratum.py](scripts/run_n4_hard_stratum.py) & [tests/test_n4_hard_stratum.py](tests/test_n4_hard_stratum.py): Reproducible CPU script and unit tests.
- [results/](results/): `n4_hard_stratum_12-01-2026.json`, `n4_summary_table_12-01-2026.csv`, and `fig_n4_hard_vs_ceiling.png` (`ax.grid(True)`).

## Reproduce (`$0.00`, CPU only)

```bash
python3 -m unittest discover -v -s experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/tests
python3 experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/scripts/run_n4_hard_stratum.py
```
