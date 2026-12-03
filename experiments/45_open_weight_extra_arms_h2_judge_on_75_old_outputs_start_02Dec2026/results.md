# Results: Open-weight extra arms under the frozen H2 judge prompt on the 75 old VeriBench outputs (12-02-2026)

**Doc link:** `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results.md`

**Status & scope:** **Diagnostic, not confirmation.** Evaluates `DEV_HISTORY_445` `75` historical Experiment 01 outputs (`25` tasks, `195` expert ratings; `no DT` — no differential testing; judge readings, not Lean-checked proofs). Per `AGENTS.md` and user instructions, headline judges in this repository remain frontier models only; all three open-weight models tested here are explicitly labelled **`"open-weight extra arm"`** (`0` Llama 4 models).
**Models & harnesses:**
- **Open-weight extra arms (`794 <= 900` total HTTP calls, `$0.00` extra spend):** `Kimi K3` (`open-weight extra arm`, `225/225` valid parses), `GLM 5.3` (`open-weight extra arm`, `219/225` valid parses), and `DeepSeek V4.1 Flash 1017` (`open-weight extra arm`, `225/225` valid parses) via **Stanford AI Gateway** (`https://aiapi-prod.stanford.edu/v1`, OpenAI-compatible `/v1/chat/completions`, `temperature = 0.0`, host key `~/keys/stanford_stair_bm_gateway_key.txt` read in memory only and never printed or written).
- **Analysis:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`; orchestrated by `Gemini 4 Carbon (High)` in `Antigravity CLI`, `ub9sc`).

## Bottom line

**Pre-registered verdict: `MIXED — OPEN-WEIGHT EXTRA ARM BIAS OR RANKING DIVERGES FROM FRONTIER (diagnostic)`** (**`H1 = TRUE`**, **`H2 = FALSE`** — reported plainly with zero post-hoc retuning):
1. **Old-cohort leniency bias (`~+0.5` points on `0..5`) generalizes across all `3/3` open-weight extra arms (`H1 = TRUE`):** On the exact frozen `225`-request (`75` outputs $\times$ `3` repeats) `H2_human_mirror_conventions_demos` prompt (`SHA-256 = d21eade7...`), **every** completed open-weight extra arm overscores the `75` old outputs with a `95%` task-cluster bootstrap interval strictly `> 0`:
   - `Kimi K3 (open-weight extra arm)`: **`+0.511 [+0.236, +0.809]`** (`mean_judge = 3.138` vs `mean_human = 2.627`)
   - `GLM 5.3 (open-weight extra arm)`: **`+0.573 [+0.240, +0.920]`** (`3.200` vs `2.627`)
   - `DeepSeek V4.1 Flash 1017 (open-weight extra arm)`: **`+0.462 [+0.024, +0.878]`** (`3.089` vs `2.627`)
   Together with Experiment 38 (`GPT-6 Astra` `+0.507` API / `+0.413` CLI; `Claude Opus 5.5` `+0.560` gateway / `+0.502` CLI), **all five model families (`Astra`, `Opus`, `Kimi K3`, `GLM 5.3`, `DeepSeek V4.1`) overscore the `75` old outputs by `+0.41` to `+0.57` points**, establishing that old-cohort leniency is prompt/cohort-intrinsic rather than a single-vendor or CLI/API quirk.
2. **Why `H2` is `FALSE` (`Kimi K3` upside over uncalibrated `Claude Opus 5.5`, while `0/3` uncalibrated arms beat the constant):**
   - `H2` Clause 1 **held**: under Experiment 38's `3`-repeat discrete histogram protocol (`eps = 1e-6`), **`0/3` open-weight extra arms beat the leave-one-task-out constant** (`RPS = 0.1826 [0.1527, 0.2152]`), because `3`-repeat integer histograms incur massive discrete cross-entropy (`CE = 7.243..7.925` vs `1.850`) and wide `25`-task `dRPS` intervals crossing `0`.
   - `H2` Clause 2 **failed in the upside direction**: **`Kimi K3 (open-weight extra arm)`** achieved **`RPS = 0.1588 [0.1233, 0.2001]`** (`dRPS = -0.0238 [-0.0832, +0.0396]`, `CE = 7.243`, `TVD = 0.556`, `ICC(A,1) = 0.766`, `Spearman = 0.769`, `Pearson = 0.811`), beating **both** cached `Claude Opus 5.5` (`RPS = 0.1793`) and Experiment 38's `Claude Code` `Opus 5.5` (`RPS = 0.1689`) on point `RPS`, `TVD`, `ICC(A,1)`, and `Pearson`, whereas `GLM 5.3` (`0.1926`) and `DeepSeek V4.1 Flash 1017` (`0.2068`) trailed `Opus`.
3. **Proper distributional post-calibration (`5`-fold task-CV `Ordinal` on `cv5_fold`) fixes both frontier and open-weight judges:** Fitting a `1`-feature cumulative-logit head (`objective = "rps"`, `alpha = 0.1`) eliminates leniency bias (`bias` moves to `-0.026..-0.036`), cuts `CE` from `~7.2–8.5` to `1.580–1.747`, and flips **all `5` individual judges plus the `3`-arm open-weight ensemble (`ow_ensemble_ordinal`, `RPS = 0.1333 [0.1170, 0.1529]`, `dRPS = -0.0494 [-0.0752, -0.0249]`)** to statistically beating the leave-one-task-out constant (`beats_constant = True`).

---

## 1. Primary Table — Exact Experiment 38 Old-75 Format (`25` tasks, `75` outputs, `195` ratings; `10,000` task-cluster draws, `seed = 20261127`)

Constant = leave-one-task-out human marginal inside the `old` set (`RPS = 0.1826 [0.1527, 0.2152]`, `CE = 1.850 [1.742, 1.969]`, `TVD = 0.674 [0.632, 0.716]`). Lower is better for `RPS`, `CE`, and `TVD`; `Spearman` and `Pearson` are secondary columns at the end:

| Judge | Old-set harness | `RPS` [95% CI] | `CE` [95% CI] | `TVD` [95% CI] | `dRPS` vs constant [95% CI] | `dCE` | `dTVD` | Mean judge / human | Bias judge − human [95% CI] | `ICC(A,1)` | Spearman | Pearson |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GPT-6 Astra` (frontier cached) | OpenAI Responses API, `high` (cached) | `0.2071 [0.1519, 0.2690]` | `8.499 [6.986, 9.956]` | `0.629 [0.527, 0.727]` | `+0.0245 [-0.0486, +0.0967]` | `+6.649` | `-0.045` | `3.133 / 2.627` | `+0.507 [+0.076, +0.900]` | `0.617` | `0.655` | `0.653` |
| `Claude Opus 5.5` (frontier cached) | Vals gateway, `max` (cached) | `0.1793 [0.1378, 0.2239]` | `8.098 [6.688, 9.501]` | `0.600 [0.502, 0.698]` | `-0.0034 [-0.0676, +0.0624]` | `+6.248` | `-0.074` | `3.187 / 2.627` | `+0.560 [+0.264, +0.873]` | `0.726` | `0.769` | `0.777` |
| **`Kimi K3 (open-weight extra arm)`** | **Stanford AI Gateway, `temp=0` (`open-weight extra arm`)** | **`0.1588 [0.1233, 0.2001]`** | **`7.243 [6.051, 8.524]`** | **`0.556 [0.473, 0.644]`** | **`-0.0238 [-0.0832, +0.0396]`** | `+5.393` | **`-0.119`** | `3.138 / 2.627` | **`+0.511 [+0.236, +0.809]`** | **`0.766`** | `0.769` | **`0.811`** |
| **`GLM 5.3 (open-weight extra arm)`** | **Stanford AI Gateway, `temp=0` (`open-weight extra arm`)** | `0.1926 [0.1489, 0.2385]` | `7.925 [6.532, 9.322]` | `0.593 [0.504, 0.687]` | `+0.0100 [-0.0520, +0.0718]` | `+6.075` | `-0.081` | `3.200 / 2.627` | **`+0.573 [+0.240, +0.920]`** | `0.634` | `0.646` | `0.679` |
| **`DeepSeek V4.1 Flash 1017 (open-weight extra arm)`** | **Stanford AI Gateway, `temp=0` (`open-weight extra arm`)** | `0.2068 [0.1590, 0.2584]` | `7.902 [6.607, 9.185]` | `0.604 [0.513, 0.693]` | `+0.0242 [-0.0367, +0.0818]` | `+6.052` | `-0.070` | `3.089 / 2.627` | **`+0.462 [+0.024, +0.878]`** | `0.519` | `0.534` | `0.542` |

*(For reference from Experiment 38's concurrent CLI rerun on the same `75` old outputs: `GPT-6 Astra` Codex CLI `RPS = 0.2092`, `bias = +0.413 [-0.020, +0.820]`; `Claude Opus 5.5` Claude Code `RPS = 0.1689`, `bias = +0.502 [+0.189, +0.838]`.)*

---

## 2. Secondary Table — `5`-Fold Task-CV Cumulative-Logit Post-Calibration (`cv5_fold`, `25` Old Tasks, `75` Outputs)

| Post-Calibrated Forecast (`cv5_fold` OOF) | `RPS` [95% CI] | `CE` [95% CI] | `TVD` [95% CI] | `dRPS` vs LOTO Const [95% CI] | `dCE` | `dTVD` | Beats Const? | Bias (`J-H`) | Spearman | Pearson |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| **`ow_ensemble_ordinal (open-weight extra arm)`** (`3` OW arms) | **`0.1333 [0.1170, 0.1529]`** | **`1.580 [1.507, 1.657]`** | **`0.599 [0.569, 0.628]`** | **`-0.0494 [-0.0752, -0.0249]`** | **`-0.270`** | **`-0.075`** | **True** | `-0.028` | `0.672` | `0.713` |
| **`ow_kimi_k3 (open-weight extra arm)`** | **`0.1401 [0.1257, 0.1568]`** | **`1.635 [1.588, 1.684]`** | **`0.627 [0.601, 0.653]`** | **`-0.0426 [-0.0636, -0.0222]`** | **`-0.215`** | **`-0.047`** | **True** | `-0.027` | `0.723` | `0.765` |
| `frontier_H2_opus` (calibrated) | `0.1432 [0.1271, 0.1624]` | `1.646 [1.594, 1.704]` | `0.629 [0.602, 0.656]` | `-0.0395 [-0.0604, -0.0195]` | `-0.204` | `-0.045` | **True** | `-0.026` | `0.716` | `0.721` |
| `ow_glm_5_3 (open-weight extra arm)` | `0.1536 [0.1341, 0.1768]` | `1.693 [1.636, 1.757]` | `0.643 [0.618, 0.671]` | `-0.0291 [-0.0483, -0.0113]` | `-0.157` | `-0.031` | **True** | `-0.028` | `0.507` | `0.559` |
| `frontier_H2_astra` (calibrated) | `0.1550 [0.1338, 0.1825]` | `1.698 [1.633, 1.795]` | `0.642 [0.616, 0.670]` | `-0.0277 [-0.0496, -0.0064]` | `-0.151` | `-0.032` | **True** | `-0.036` | `0.538` | `0.527` |
| `ow_deepseek_v4_1_flash (open-weight extra arm)` | `0.1650 [0.1396, 0.1950]` | `1.747 [1.675, 1.836]` | `0.657 [0.630, 0.687]` | `-0.0176 [-0.0334, -0.0034]` | `-0.103` | `-0.017` | **True** | `-0.035` | `0.375` | `0.343` |

---

## 3. Call Accounting, Completeness, and Explicit List of Every Failed / Missing Attempt

- **Total Stanford AI Gateway HTTP calls across all passes:** **`794 <= 900`** (`7` in smoke + `733` in full pass 1 at `max_tokens = 16384` + `54` in single-pass `GLM 5.3` resume at `max_tokens = 32768`; `3` `GET /v1/models` + `791` `POST /v1/chat/completions`).
- **Per-arm completeness (`75/75` old artifacts covered on every arm, `0` artifacts imputed):**
  1. **`Kimi K3 (open-weight extra arm)`:** **`225/225` valid `strict_json` parses** (`75/75` artifacts with `3/3` repeats; median `26.44s`, mean `31.64s`). `3` initial attempts (`13_MyUppercase__agent1#r1`, `1_MyAdd__agent2#r2`, `humaneval_8_sum_product__agent1#r1`) emitted key typo `"final_score_1_5": 1` instead of `"final_score_0_5"`, were flagged `unparsable`, and succeeded on `attempt = 2` (`228` total attempts).
  2. **`DeepSeek V4.1 Flash 1017 (open-weight extra arm)`:** **`225/225` valid `strict_json` parses** (`75/75` artifacts with `3/3` repeats; median `11.05s`, mean `13.52s`). `2` initial attempts hit `finish_reason = "length"` at `16,384` tokens and succeeded on `attempt = 2` (`227` total attempts).
  3. **`GLM 5.3 (open-weight extra arm)`:** **`219/225` (`97.3%` >= `214/225` completeness gate) valid `strict_json` parses** (`70` artifacts with `3/3` repeats, `4` artifacts with `2/3` repeats, `1` artifact with `1/3` repeat, **`0` artifacts with `0` repeats**; median `65.09s`). Because `GLM 5.3` spends `6,500–32,000+` internal reasoning tokens before emitting JSON, `111` attempts hit `finish_reason = "length"` (`empty_response`) at `16,384` tokens (`pass 1`) plus `6` attempts at `32,768` tokens (`pass 2`, leaving **`6` missing request IDs**: `1_MyAdd__agent2#r2`, `5_unsafeFormatString_safe__agent0#r2`, `5_unsafeFormatString_safe__agent0#r3`, `5_unsafeFormatString_safe__agent1#r1`, `9_pathTraversal_safe__agent0#r3`, `humaneval_8_sum_product__agent1#r2`). All `336` attempts are preserved in `results/raw_old75_gw_glm_5_3.jsonl`.

---

## 4. Caveats

1. **Diagnostic, not confirmation; extra arms only:** Evaluated on opened `DEV_HISTORY_445` `old` (`75` outputs, `25` tasks, `no DT`, not Lean-checked proofs). Per `AGENTS.md`, headline judges remain frontier models only; open-weight models are extra arms only (`0` Llama 4 models).
2. **Privacy & key hygiene:** Temporary `/tmp/exp45_requests_h2_old75_r3.jsonl` was deleted after completion; zero old solver source code, prompts, API keys, rater names, or rater-level rows appear in any repository file.

---

## Appendix: Exact Source File for Every Reported Number

| Reported Quantity / Table Row | Exact Source File | Key / Filter |
| --- | --- | --- |
| `/v1/models` `9`-model catalog (`0` Llama 4) | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/models_catalog_12-02-2026.json` | `models` |
| Gateway HTTP call receipts (`7` + `733` + `54` = `794 <= 900`) | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/run_receipt_{smoke,full_pass1,full}_12-02-2026.json` | `total_http_calls_this_process`, `arms` |
| Raw responses, status, HTTP codes, and elapsed times (`228` + `336` + `227` attempts) | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/raw_old75_gw_{kimi_k3,glm_5_3,deepseek_v4_1_flash}.jsonl` | Per-attempt JSONL records |
| Parsed valid integer `0..5` scores (`669` rows = `225 + 219 + 225`) | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/exp45_old75_open_weight_scores_12-02-2026.csv` | All rows |
| Section 1 (`Exp 38`-identical Old-75 table) | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/exp45_exp38_table_12-02-2026.csv` | `5` judge rows |
| Verdict (`MIXED...`), `H1 = true`, `H2 = false`, Section 2 (`cv5_ordinal_post_calibrated_old75_evaluation`), and completeness / failed-attempt lists | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/exp45_metrics_12-02-2026.json` | `hypotheses`, `completeness`, `exp38_format_old75_evaluation`, `cv5_ordinal_post_calibrated_old75_evaluation` |
| Visual bias & `RPS` forest plots (`ax.grid(True)` on both panels) | `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/results/fig_exp45_open_weight_old75.png` | Generated by `scripts/analyze_exp45.py` |

## Light QA note (12-03-2026)

Light QA (12-03-2026, ub9sc, Claude Sonnet 5.5 in a headless Claude Code run, CPU reads only, no model call on the data, analysis code not re-run): re-read this whole results.md (not only the job log) and checked that the bottom line, the hypothesis table and the body tables agree; re-did the arithmetic that can be redone from the printed numbers (differences of rounded RPS values, ratios, percentage shares); confirmed every linked file in this folder exists; scanned the folder for API keys, private keys and e-mail addresses (none found). Not done: re-deriving numbers from the CSV/JSON receipts, re-running scripts or tests, independent re-review by another model (the full mega QA is a separate task).

**This experiment:** Verdict MIXED stands (H1 TRUE, H2 FALSE). Arithmetic checked: bias = mean judge - 2.627 (Kimi 0.511, GLM 0.573, DeepSeek 0.462); dRPS vs the 0.1826 constant (Kimi -0.0238, GLM +0.0100, DeepSeek +0.0242); calibrated ensemble 0.1333 - 0.1826 = -0.0493 (printed -0.0494); gateway calls 3 + 791 = 794 and attempts 228 + 336 + 227 = 791. The open-weight models are labelled extra arms, not headline judges, as the repo's rule requires. GLM 5.3 is 219/225 valid (6 missing requests listed). Kimi K3 and GLM 5.3 for Exp 46 are a different run and are incomplete there.
