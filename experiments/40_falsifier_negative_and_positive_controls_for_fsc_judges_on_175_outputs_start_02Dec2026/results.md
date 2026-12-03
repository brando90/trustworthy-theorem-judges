# Experiment 40 results: Negative and positive controls (falsifier) for `candidate-fsc-v1` and `FG8_3fam_struct` on 175 outputs (12-02-2026)

**Doc link:** `experiments/40_falsifier_negative_and_positive_controls_for_fsc_judges_on_175_outputs_start_02Dec2026/results.md`

**Bottom line (`PASS (diagnostic)` — diagnostic, not confirmation):** Both `candidate-fsc-v1` and `FG8_3fam_struct` pass all three pre-registered negative-control falsifiers on ranked probability score (`RPS`), cross-entropy (`CE`), and total variation distance (`TVD`) across the `50`-task (`175`-artifact, `445`-rating) `DEV_HISTORY_445` panel and within both `old` (`25` tasks, `75` artifacts) and `new` (`25` tasks, `100` artifacts) cohorts separately, while the out-of-fold human-mean positive control (`PC1_oof_ordinal_human_mean`) clears every test at Monte Carlo floor `p_null = 0.0001` (`10,000` permutation draws and `10,000` task-cluster bootstrap draws, `seed = 20261127`, `$0.00`, `no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `no DT`, not Lean-checked proofs). Specifically:
1. **Strictest item-level falsifier (`NC1_within_task_forecast_shuffle` — shuffling forecasts across candidates of the *same* task):** On `pooled` (`50` tasks, `175` items), `candidate-fsc-v1`'s observed gain `dRPS = -0.0502` lies strictly below the `NC1` `95%` null band `[-0.0396, -0.0229]` (`null mean = -0.0302`, `p_null = 0.0001`), and `FG8_3fam_struct`'s `dRPS = -0.0501` lies strictly below `[-0.0366, -0.0171]` (`null mean = -0.0256`, `p_null = 0.0001`). Crucially, `NC1` decomposes *how* each cohort's gain arises: on `old` (`3` samples of one model per task), **`82.2%` (`-0.0653 / -0.0794`)** of `candidate-fsc-v1`'s `dRPS` gain is task-level difficulty (`-0.0794 < -0.0743`, `p_null = 0.0002`), whereas on `new` (`4` distinct frontier vendor agents per task), **`85.9%` (`-0.0244 / -0.0283`)** of `candidate-fsc-v1`'s gain (`-0.0283 < -0.0193`, `p_null = 0.0002`) and **`84.2%` (`-0.0319 / -0.0379`)** of `FG8_3fam_struct`'s gain (`-0.0379 < -0.0240`, `p_null = 0.0001`) come from genuine within-task candidate-level discrimination.
2. **Label-permutation falsifiers (`NC2_permuted_rater_labels`, `NC2b_within_rater_id_shuffle_new`, `NC3_shuffled_labels_across_tasks`, `NC3b_task_block_shuffle_within_cohort`):** Under random rater-score or across-task histogram assignment within each cohort, sharp/varying judge forecasts perform **worse** than `foldwise_set_aware_constant` (`NC2` pooled null `95%` band `[+0.0354, +0.0578]` for `candidate-fsc-v1` and `[+0.0391, +0.0612]` for `FG8_3fam_struct`; `NC3` pooled `[+0.0281, +0.0602]` and `[+0.0306, +0.0638]`), separated from the real `-0.0502` / `-0.0501` gains at `p_null = 0.0001` (`0/10,000` null draws `<= obs`).
3. **Power verification (`PC1_oof_ordinal_human_mean`):** An out-of-fold `5`-threshold cumulative-logit head seeing only each artifact's scalar human mean achieves `RPS = 0.0342 [0.0264, 0.0426]` (`dRPS = -0.0844 [-0.1100, -0.0610]`, near the `0.0300` multi-rater empirical floor) and clears `NC1`, `NC2`, and `NC3` on `pooled`, `old`, and `new` (`p_null = 0.0001`, `H0_power = TRUE`). Because all `175` artifacts belong to opened `DEV_HISTORY_445`, passing these negative controls proves non-spurious item-level alignment on development history, **not** sealed Wave-2 confirmation or formal specification trustworthiness.

- **Pre-registration:** [PREREG.md](PREREG.md) (written before tests, scripts, and execution)
- **Receipts & plot:** [results/exp40_falsifier_12-02-2026.json](results/exp40_falsifier_12-02-2026.json), [results/exp40_summary_table_12-02-2026.csv](results/exp40_summary_table_12-02-2026.csv), [results/exp40_null_bands_12-02-2026.csv](results/exp40_null_bands_12-02-2026.csv), [results/fig_exp40_falsifier_controls.png](results/fig_exp40_falsifier_controls.png)

## 1. Pre-registered hypotheses and verdicts

| Hypothesis | Rule (from [PREREG.md](PREREG.md)) | Measured value | Verdict |
| --- | --- | --- | --- |
| `H0_power` | `PC1_oof_ordinal_human_mean` satisfies `dRPS_obs < null_lo_2.5%` on `NC1`, `NC2`, `NC3` across `pooled`, `old`, and `new` | All `9/9` strata/controls pass (`pooled dRPS = -0.0844` vs `NC1` `lo = -0.0578`, `NC2` `+0.0645`, `NC3` `+0.0558`; all `p_null = 0.0001`) | **TRUE** |
| `H1` | `candidate-fsc-v1` satisfies `dRPS_obs < null_lo_2.5%` on `pooled` `NC1`, `NC2`, and `NC3` | `dRPS_obs = -0.0502` vs `NC1` `[-0.0396, -0.0229]`, `NC2` `[+0.0354, +0.0578]`, `NC3` `[+0.0281, +0.0602]` (all `p_null = 0.0001`) | **TRUE** |
| `H2` | `FG8_3fam_struct` satisfies `dRPS_obs < null_lo_2.5%` on `pooled` `NC1`, `NC2`, and `NC3` | `dRPS_obs = -0.0501` vs `NC1` `[-0.0366, -0.0171]`, `NC2` `[+0.0391, +0.0612]`, `NC3` `[+0.0306, +0.0638]` (all `p_null = 0.0001`) | **TRUE** |
| `H3` | Both judges pass `NC1` within-task shuffle (`dRPS_obs < null_lo_2.5%`) on `old` and `new` separately | `candidate-fsc-v1`: `old -0.0794 < -0.0743` (`p = 0.0002`), `new -0.0283 < -0.0193` (`p = 0.0002`); `FG8_3fam_struct`: `old -0.0665 < -0.0619` (`p = 0.0001`), `new -0.0379 < -0.0240` (`p = 0.0001`) | **TRUE** |
| **Overall** | `H0_power`, `H1`, `H2`, and `H3` all hold with `175/175` completeness | All four hold; `175/175` artifacts, `50/50` tasks, `445/445` ratings (`0` failed/skipped) | **`PASS (diagnostic)`** |

## 2. Observed metric panel (`RPS`, `CE`, `TVD` primary with 95% task-cluster bootstrap CIs; correlations secondary)

All bootstrap intervals use `10,000` task-cluster draws (`seed = 20261127`). Lower is better for `RPS`, `CE`, and `TVD`.

| Forecast | Stratum (`tasks / items`) | RPS [95% CI] | CE [95% CI] | TVD [95% CI] | Paired `dRPS` vs Set Const [95% CI] | Paired `dCE` [95% CI] | Paired `dTVD` [95% CI] | Spearman [95% CI] | Pearson [95% CI] |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `foldwise_set_aware_constant` | pooled (`50 / 175`) | 0.1186 [0.0924, 0.1458] | 1.308 [1.089, 1.527] | 0.492 [0.435, 0.550] | reference | reference | reference | 0.430 [0.216, 0.614] | 0.625 [0.463, 0.769] |
| `candidate-fsc-v1` | pooled (`50 / 175`) | 0.0684 [0.0528, 0.0866] | 1.003 [0.804, 1.232] | 0.345 [0.303, 0.388] | -0.0502 [-0.0726, -0.0290] | -0.305 [-0.486, -0.119] | -0.147 [-0.193, -0.104] | 0.775 [0.612, 0.881] | 0.898 [0.803, 0.957] |
| `candidate-fsc-v1` | old (`25 / 75`) | 0.1031 [0.0797, 0.1340] | 1.460 [1.168, 1.840] | 0.427 [0.373, 0.483] | -0.0794 [-0.1201, -0.0412] | -0.393 [-0.724, -0.034] | -0.243 [-0.318, -0.169] | 0.794 [0.597, 0.919] | 0.813 [0.610, 0.945] |
| `candidate-fsc-v1` | new (`25 / 100`) | 0.0424 [0.0279, 0.0581] | 0.661 [0.472, 0.862] | 0.283 [0.234, 0.336] | -0.0283 [-0.0500, -0.0095] | -0.238 [-0.430, -0.079] | -0.076 [-0.111, -0.042] | 0.383 [0.036, 0.662] | 0.827 [0.566, 0.926] |
| `FG8_3fam_struct` | pooled (`50 / 175`) | 0.0685 [0.0526, 0.0865] | 0.914 [0.753, 1.081] | 0.340 [0.297, 0.387] | -0.0501 [-0.0747, -0.0263] | -0.394 [-0.564, -0.231] | -0.152 [-0.200, -0.104] | 0.852 [0.758, 0.905] | 0.890 [0.807, 0.943] |
| `FG8_3fam_struct` | old (`25 / 75`) | 0.1159 [0.0917, 0.1428] | 1.398 [1.214, 1.595] | 0.467 [0.407, 0.529] | -0.0665 [-0.1125, -0.0200] | -0.454 [-0.735, -0.160] | -0.202 [-0.289, -0.113] | 0.722 [0.467, 0.876] | 0.756 [0.558, 0.879] |
| `FG8_3fam_struct` | new (`25 / 100`) | 0.0329 [0.0229, 0.0430] | 0.551 [0.413, 0.691] | 0.245 [0.212, 0.282] | -0.0379 [-0.0614, -0.0169] | -0.348 [-0.554, -0.171] | -0.114 [-0.162, -0.069] | 0.655 [0.399, 0.811] | 0.930 [0.821, 0.966] |
| `PC1_oof_ordinal_human_mean` | pooled (`50 / 175`) | 0.0342 [0.0264, 0.0426] | 0.535 [0.418, 0.667] | 0.122 [0.096, 0.155] | -0.0844 [-0.1100, -0.0610] | -0.773 [-0.962, -0.590] | -0.370 [-0.429, -0.310] | 0.974 [0.940, 0.991] | 0.999 [0.998, 0.999] |

## 3. Negative-control null distributions vs observed gains (`10,000` permutation draws each)

| Forecast | Negative Control | Stratum | Observed `dRPS` | Null `dRPS` Mean `[95% Band]` | `p_null` (`RPS`) | Observed `dCE` vs Null `[95% Band]` | Observed `dTVD` vs Null `[95% Band]` | Pass `RPS` Band? |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `candidate-fsc-v1` | `NC1` Within-task shuffle | pooled | -0.0502 | -0.0302 `[-0.0396, -0.0229]` | 0.0001 | -0.305 vs `[-0.202, -0.039]` | -0.147 vs `[-0.123, -0.090]` | **PASS** |
| `candidate-fsc-v1` | `NC1` Within-task shuffle | old | -0.0794 | -0.0653 `[-0.0743, -0.0570]` | 0.0002 | -0.393 vs `[-0.328, -0.092]` | -0.243 vs `[-0.223, -0.172]` | **PASS** |
| `candidate-fsc-v1` | `NC1` Within-task shuffle | new | -0.0283 | -0.0040 `[-0.0193, +0.0062]` | 0.0002 | -0.238 vs `[-0.172, +0.038]` | -0.076 vs `[-0.062, -0.018]` | **PASS** |
| `candidate-fsc-v1` | `NC2` Permuted rater labels | pooled | -0.0502 | +0.0468 `[+0.0354, +0.0578]` | 0.0001 | -0.305 vs `[+0.452, +0.694]` | -0.147 vs `[+0.020, +0.064]` | **PASS** |
| `candidate-fsc-v1` | `NC2b` Within-rater-ID (new) | new | -0.0283 | +0.0217 `[+0.0130, +0.0285]` | 0.0001 | -0.238 vs `[+0.114, +0.280]` | -0.076 vs `[+0.016, +0.058]` | **PASS** |
| `candidate-fsc-v1` | `NC3` Shuffled across tasks | pooled | -0.0502 | +0.0446 `[+0.0281, +0.0602]` | 0.0001 | -0.305 vs `[+0.368, +0.721]` | -0.147 vs `[+0.004, +0.057]` | **PASS** |
| `candidate-fsc-v1` | `NC3b` Task-block shuffle | pooled | -0.0502 | +0.0407 `[+0.0155, +0.0641]` | 0.0001 | -0.305 vs `[+0.263, +0.758]` | -0.147 vs `[-0.021, +0.060]` | **PASS** |
| `FG8_3fam_struct` | `NC1` Within-task shuffle | pooled | -0.0501 | -0.0256 `[-0.0366, -0.0171]` | 0.0001 | -0.394 vs `[-0.271, -0.087]` | -0.152 vs `[-0.123, -0.088]` | **PASS** |
| `FG8_3fam_struct` | `NC1` Within-task shuffle | old | -0.0665 | -0.0518 `[-0.0619, -0.0439]` | 0.0001 | -0.454 vs `[-0.421, -0.268]` | -0.202 vs `[-0.191, -0.151]` | **PASS** |
| `FG8_3fam_struct` | `NC1` Within-task shuffle | new | -0.0379 | -0.0060 `[-0.0240, +0.0063]` | 0.0001 | -0.348 vs `[-0.215, +0.079]` | -0.114 vs `[-0.085, -0.032]` | **PASS** |
| `FG8_3fam_struct` | `NC2` Permuted rater labels | pooled | -0.0501 | +0.0504 `[+0.0391, +0.0612]` | 0.0001 | -0.394 vs `[+0.354, +0.534]` | -0.152 vs `[+0.028, +0.071]` | **PASS** |
| `FG8_3fam_struct` | `NC2b` Within-rater-ID (new) | new | -0.0379 | +0.0281 `[+0.0185, +0.0359]` | 0.0001 | -0.348 vs `[+0.206, +0.382]` | -0.114 vs `[+0.024, +0.072]` | **PASS** |
| `FG8_3fam_struct` | `NC3` Shuffled across tasks | pooled | -0.0501 | +0.0477 `[+0.0306, +0.0638]` | 0.0001 | -0.394 vs `[+0.273, +0.561]` | -0.152 vs `[+0.012, +0.065]` | **PASS** |
| `FG8_3fam_struct` | `NC3b` Task-block shuffle | pooled | -0.0501 | +0.0436 `[+0.0188, +0.0675]` | 0.0001 | -0.394 vs `[+0.185, +0.575]` | -0.152 vs `[-0.012, +0.066]` | **PASS** |
| `PC1` Human-Mean Oracle | `NC1` Within-task shuffle | pooled | -0.0844 | -0.0434 `[-0.0578, -0.0319]` | 0.0001 | -0.773 vs `[-0.278, +0.222]` | -0.370 vs `[-0.267, -0.207]` | **PASS** |
| `PC1` Human-Mean Oracle | `NC2` Permuted rater labels | pooled | -0.0844 | +0.0789 `[+0.0645, +0.0929]` | 0.0001 | -0.773 vs `[+1.918, +2.455]` | -0.370 vs `[+0.041, +0.102]` | **PASS** |
| `PC1` Human-Mean Oracle | `NC3` Shuffled across tasks | pooled | -0.0844 | +0.0773 `[+0.0558, +0.0975]` | 0.0001 | -0.773 vs `[+1.821, +2.606]` | -0.370 vs `[+0.008, +0.081]` | **PASS** |

## 4. Denominators, completeness, and caveats

- **Denominators & completeness:** `175/175` artifacts (`50/50` tasks: `75` old across `25` tasks / `195` ratings + `100` new across `25` tasks / `250` ratings = `445/445` ratings in `DEV_HISTORY_445`). **Failed or skipped table entries: `0` failed, `0` skipped.**
- **Caveats:**
  1. **Diagnostic, not confirmation:** All `175` artifacts belong to `DEV_HISTORY_445`, which was already opened in Experiments 27–37. Clearing permutation falsifiers rules out pure cohort/task-mean artifacts on this panel; it is **not** a sealed Wave-2 test and does **not** certify a trustworthy judge.
  2. **Between-task vs within-task share differs sharply by cohort:** On `old` (`3` stochastic samples of `claude-3-7-sonnet` per task), `82.2%` of `candidate-fsc-v1`'s `dRPS` gain (`-0.0653` of `-0.0794`) survives `NC1` within-task shuffling because whole tasks succeed or fail together (including `5` placeholder tasks). On `new` (`4` distinct frontier agents per task), only `14.1%` (`-0.0040` of `-0.0283`) survives `NC1` shuffling, so `85.9%` of the new-set gain is true within-task agent separation.
  3. **No formal verification:** `no DT` (no differential testing) and not Lean-checked proofs.

## Appendix: Provenance and Source File for Every Number

- **Execution harness & model:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`), orchestrated by `Gemini 4 Carbon (High)` in `Antigravity CLI`, `$0.00` spend, `0` model calls, `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, and `XAI_API_KEY` unset.

| Number(s) in Report | Exact Source File & Field / Row |
| --- | --- |
| Observed `RPS`, `CE`, `TVD`, `dRPS`, `dCE`, `dTVD`, `Spearman`, `Pearson` & 95% CIs (Section 2 table) | `results/exp40_summary_table_12-02-2026.csv` rows `2–13` & `results/exp40_falsifier_12-02-2026.json` `observed_bootstrap_panel` |
| `NC1`, `NC2`, `NC2b`, `NC3`, `NC3b` null means, `95%` null bands, `p_null`, and pass flags (Bottom line, Section 1, Section 3) | `results/exp40_null_bands_12-02-2026.csv` rows `2–40` & `results/exp40_falsifier_12-02-2026.json` `null_controls` |
| Multi-rater `RPS` empirical floor `0.0300` (`175` artifacts) | `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/results.md` line `36` |
| Pinned upstream inputs (`artifacts_445`, `candidate-fsc-v1`, `phase0_oof_forecasts`, `exp09` digest) | `results/exp40_falsifier_12-02-2026.json` `pinned_sha256` |

## Light QA note (12-03-2026)

Light QA (12-03-2026, ub9sc, Claude Sonnet 5.5 in a headless Claude Code run, CPU reads only, no model call on the data, analysis code not re-run): re-read this whole results.md (not only the job log) and checked that the bottom line, the hypothesis table and the body tables agree; re-did the arithmetic that can be redone from the printed numbers (differences of rounded RPS values, ratios, percentage shares); confirmed every linked file in this folder exists; scanned the folder for API keys, private keys and e-mail addresses (none found). Not done: re-deriving numbers from the CSV/JSON receipts, re-running scripts or tests, independent re-review by another model (the full mega QA is a separate task).

**This experiment:** Verdict PASS (diagnostic) stands: H0_power, H1, H2, H3 in the hypothesis table match the Section 3 null bands (for example candidate-fsc-v1 pooled NC1 observed -0.0502 vs lower null band -0.0396). The cohort shares check out: 0.0653/0.0794 = 82.2%; 0.0319/0.0379 = 84.2%; the new-cohort 85.9% is 1 - 0.0040/0.0283 (0.0244/0.0283 would print 86.2%, a rounding difference). Gains here are task-level and cohort-level structure on the opened development panel, not sealed confirmation.
