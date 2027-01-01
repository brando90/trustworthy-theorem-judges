# Bound the Opus fallback forecast gaps with Astra and Argon · 01-01-2027

This retrospective study supports trustworthy formal specification coverage judging by quantifying how ten forecasts recorded under a different Opus harness can change comparisons among the published judges.

See the [preregistration](PREREG.md), [results and derivation](results.md), and [aggregate output](summary.json).

## Reproduce from the repository root

```sh
experiment=experiments/97_bound_opus_fallback_forecast_gaps_with_astra_and_argon_start_01Jan2027
python3 -B "$experiment/analyze.py" | diff -u "$experiment/summary.json" -
python3 -B -m unittest discover -s "$experiment" -v
```

The script needs Python 3 and a local Git object store containing the pinned commit and three published forecast blobs listed in `summary.json`. Sparse checkout is sufficient. The script disables Git lazy fetching and exits with the missing path if a blob is absent. Experiment 39 remains sealed.
