# Cheap proxy-metric search on held-out tasks vs constant baselines and frontier judges

**Doc link:** `experiments/43_cheap_proxy_metric_search_on_held_out_tasks_vs_frontier_judges_start_02Dec2026/README.md`

**Status:** Completed 12-02-2026 (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `$0.00` spend, `0` model calls). **Diagnostic, not confirmation** (`DEV_HISTORY_445`, `no DT`, not Lean-checked proofs).

**TLDR:** Pre-registered verdict **`INCONCLUSIVE — NEITHER PROXY BEATS CONSTANT NOR FRONTIER CLEARLY BEATS PROXY (diagnostic)`** (`H1 = FALSE`, `H2 = FALSE`, zero retuning):
- **Zero cheap proxies clear the set-aware constant bar (`H1 = FALSE`, `0/13` proxy families):** Selecting strictly on the `10` validation tasks (`577` total candidates across `9` syntactic/strong-tests-style Lean heuristics and `P0` raw `thm_ratio` interpolation) chooses `C9_struct4` (`val_rps = 0.0676`). On the `20` held-out test tasks (`70` artifacts), `selected_cheap_proxy` achieves `RPS = 0.0980 [0.0584, 0.1507]` vs `exp27_set_aware_constant` `0.1088` (`dRPS = -0.0109 [-0.0424, +0.0226]`; `+0.0019` worse than constant on the `10` new test tasks). On `50`-task nested OOF (`175` artifacts), `nested_cheap_proxy` (`RPS = 0.1025`) likewise fails (`dRPS = -0.0161 [-0.0382, +0.0048]`, `new` `Spearman = -0.0583`).
- **Frontier judges decisively beat cheap proxies at `50` tasks, while `20` test tasks is underpowered (`H2 = FALSE` on the strict conjunction):** On `50`-task nested OOF, **both** `candidate-fsc-v1` (`dRPS vs proxy = -0.0341 [-0.0581, -0.0112]`) and `FG8_3fam_struct` (`dRPS vs proxy = -0.0340 [-0.0601, -0.0095]`) statistically beat `nested_cheap_proxy` (`-33.2%` lower `RPS`), whereas on the `20`-task test slice `frontier_F8` (`0.0737`, `dRPS = -0.0243 [-0.0788, +0.0188]`) and `frontier_H4_3fam` (`0.0759`, `dRPS = -0.0221 [-0.0777, +0.0235]`) improve point `RPS` by `24.8%` and `22.6%` (`F8` beats proxy on the `10` new test tasks, `-0.0286 [-0.0643, -0.0029]`) without clearing `95% CI < 0` at `m = 20 < 23` tasks.

## Files

| Path | Description |
| --- | --- |
| [PREREG.md](PREREG.md) | Dated pre-registration written before tests, scripts, or results (`H1`, `H2`, `9` heuristics, `577` candidates, strict `train -> val` selection rule, SHA-256 pins). |
| [results.md](results.md) | Full report (`RPS`, `CE`, `TVD` primary; `Spearman`/`Pearson` secondary; source-file appendix). |
| [scripts/run_exp43_proxy_search.py](scripts/run_exp43_proxy_search.py) | Deterministic feature extractor (`175/175` Lean SHA-256 checks), `train -> val -> test` + `50`-task nested CV runner, and plotter (`ax.grid(True)`). |
| [tests/test_exp43_proxy_search.py](tests/test_exp43_proxy_search.py) | `3` unit tests (vacuity/spam/strong-tests controls, PMF interpolation, zero split leakage). |
| [results/validation_selection_12-02-2026.json](results/validation_selection_12-02-2026.json) | Frozen `train -> val` selection log written before touching `test`. |
| [results/exp43_proxy_search_12-02-2026.json](results/exp43_proxy_search_12-02-2026.json) | Machine-readable verdicts, fold choices, and full bootstrap metrics. |
| [results/exp43_proxy_summary_12-02-2026.csv](results/exp43_proxy_summary_12-02-2026.csv) | Tabular metrics across `20`-task test and `50`-task nested OOF panels. |
| [results/fig_exp43_proxy_search.png](results/fig_exp43_proxy_search.png) | Two-panel forest plot comparing cheap proxies, constants, and frontier judges (`ax.grid(True)`). |
