# Open-weight extra arms under the frozen H2 judge prompt on the 75 old VeriBench outputs

**Doc link:** `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/README.md`

**Status:** Completed 12-02-2026 (`Kimi K3`, `GLM 5.3`, and `DeepSeek V4.1 Flash 1017` via Stanford AI Gateway `https://aiapi-prod.stanford.edu/v1`, `794 <= 900` total HTTP calls, `$0.00` extra spend; CPU analysis `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`). **Diagnostic, not confirmation** (`DEV_HISTORY_445` old `75` outputs, `no DT`, not Lean-checked proofs; open-weight models explicitly labelled `"open-weight extra arm"`, zero Llama 4).

**TLDR:** Pre-registered verdict **`MIXED — OPEN-WEIGHT EXTRA ARM BIAS OR RANKING DIVERGES FROM FRONTIER (diagnostic)`** (`H1 = TRUE`, `H2 = FALSE`):
- **Positive `+0.46..+0.57` old-cohort leniency bias generalizes across all `3/3` open-weight extra arms (`H1 = TRUE`):** `Kimi K3 (open-weight extra arm)` `+0.511 [+0.236, +0.809]` (`225/225` valid parses), `GLM 5.3 (open-weight extra arm)` `+0.573 [+0.240, +0.920]` (`219/225` valid parses), and `DeepSeek V4.1 Flash 1017 (open-weight extra arm)` `+0.462 [+0.024, +0.878]` (`225/225` valid parses), matching frontier `GPT-6 Astra` (`+0.507`) and `Claude Opus 5.5` (`+0.560`).
- **Surprise `Kimi K3` upside (`H2 = FALSE`):** While `0/3` uncalibrated `3`-repeat arms beat the leave-one-task-out constant (`RPS = 0.1826`), **`Kimi K3 (open-weight extra arm)`** scores **`RPS = 0.1588 [0.1233, 0.2001]`** (`TVD = 0.556`, `ICC(A,1) = 0.766`, `Pearson = 0.811`), outperforming uncalibrated `Claude Opus 5.5` (`0.1793` gateway / `0.1689` CLI) and `GPT-6 Astra` (`0.2071`). Under `5`-fold `Ordinal` post-calibration (`cv5_fold`), all `5` individual judges and the `3`-model open-weight ensemble (`ow_ensemble_ordinal`, `RPS = 0.1333`, `dRPS = -0.0494 [-0.0752, -0.0249]`) beat the constant with near-zero bias (`-0.03`).

## Files

| Path | Description |
| --- | --- |
| [PREREG.md](PREREG.md) | Dated pre-registration written before any `/v1/chat/completions` call (`H1`, `H2`, SHA-256 pins, `<= 900` call cap, zero Llama 4). |
| [results.md](results.md) | Full report with Experiment 38-identical Old-75 table, `5`-fold post-calibrated table, failed/missing attempt log, and source-file appendix. |
| [scripts/render_h2_old75.py](scripts/render_h2_old75.py) | Renders `225` old-set `H2` requests to `/tmp` (`SHA-256 = d21eade7...`; refuses repo paths). |
| [scripts/run_open_weight_gateway.py](scripts/run_open_weight_gateway.py) | Resumable Stanford AI Gateway runner (`MAX_TOTAL_GATEWAY_CALLS` guard, key in memory only, zero Llama 4). |
| [scripts/analyze_exp45.py](scripts/analyze_exp45.py) | Pure-CPU Experiment 38-compatible scorer, `5`-fold `Ordinal` post-calibrator, and plotter (`ax.grid(True)`). |
| [tests/test_exp45_open_weight.py](tests/test_exp45_open_weight.py) | `3` unit tests (`d21eade7...` render check, parser + Llama 4 guard, Experiment 38 metric parity). |
| [results/exp45_exp38_table_12-02-2026.csv](results/exp45_exp38_table_12-02-2026.csv) | Exact Experiment 38 Old-75 table with `"open-weight extra arm"` labels. |
| [results/exp45_old75_open_weight_scores_12-02-2026.csv](results/exp45_old75_open_weight_scores_12-02-2026.csv) | `669` parsed `0..5` scores (`225` Kimi K3 + `219` GLM 5.3 + `225` DeepSeek V4.1 Flash 1017). |
| [results/exp45_metrics_12-02-2026.json](results/exp45_metrics_12-02-2026.json) | Full bootstrap metrics, completeness accounting, and failed-attempt log. |
| [results/fig_exp45_open_weight_old75.png](results/fig_exp45_open_weight_old75.png) | Two-panel leniency bias & `RPS` forest plot (`ax.grid(True)`). |
