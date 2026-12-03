# Pre-registration: Open-weight extra arms under the frozen H2 judge prompt on the 75 old VeriBench outputs (12-02-2026)

**Doc link:** `experiments/45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026/PREREG.md`

**Dated:** 12-02-2026, written before any test, runner script, or `/v1/chat/completions` model call for Experiment 45 was created or executed (`GET /v1/models` read-only catalog listing executed first per user instructions to verify available open-weight model IDs and exclude any Llama 4 model).
**Owner:** Brando Miranda. **Orchestrated by:** `Gemini 4 Carbon (High)` in `Antigravity CLI` (`ub9sc` / `ub9` = ultimate brando9 scalable coworker). **Execution harness:** Stanford AI Gateway (`https://aiapi-prod.stanford.edu/v1`, OpenAI-compatible HTTP endpoint using host key file `~/keys/stanford_stair_bm_gateway_key.txt` in memory only — never printed, echoed, or written anywhere) + `Python 3.12.3` / `NumPy 2.2.6` / `SciPy 1.17.1` / `Matplotlib 3.10.8` on `skampere1`.
**Status & scope:** **Diagnostic, not confirmation** (`DEV_HISTORY_445` `75` historical Experiment 01 outputs across `25` tasks, `195` expert ratings; `no DT` — no differential testing; judge readings, not Lean-checked proofs). Per `AGENTS.md` and user instructions, headline judges in this repository remain frontier models only; all open-weight models tested here are explicitly labelled **`"open-weight extra arm"`**.

## 1. Question

When open-weight large language models (`Kimi K3`, `GLM 5.3`, and `DeepSeek V4.1 Flash 1017`, each labelled `"open-weight extra arm"`) are evaluated on the exact frozen `225`-request (`75` artifacts $\times$ `3` repeats) old-set `H2_human_mirror_conventions_demos` prompt via the Stanford AI Gateway:
1. Do `"open-weight extra arm"` models exhibit the same systematic positive leniency bias (`mean(judge) - mean(human) > 0` on `0..5`) on the `75` old outputs observed for frontier `GPT-6 Astra` (`+0.51` API / `+0.41` CLI) and `Claude Opus 5.5` (`+0.56` gateway / `+0.50` CLI)?
2. On proper distributional metrics (`RPS`, `CE`, `TVD` against the leave-one-task-out human marginal constant, matching Experiment 38's exact table, plus `5`-fold task-CV cumulative-logit post-calibration on `cv5_fold`), does any single `"open-weight extra arm"` beat the leave-one-task-out constant or match frontier `Claude Opus 5.5`?

## 2. Gateway Catalog Discovery, Selected Open-Weight Extra Arms, and Call Cap

1. **Verified `/v1/models` catalog on `https://aiapi-prod.stanford.edu/v1` (`9` total models, `0` Llama 4 models):**
   - Closed commercial models (`5`, excluded from Experiment 45 calls): `claude-fable-5-1`, `claude-opus-5-5`, `claude-sonnet-5-5`, `gpt-6-astra`, `gpt-6.1-sol`.
   - Open-weight models (`4`, zero Llama 4): `Kimi K3`, `GLM 5.3`, `GLM 5.3 Flash`, `DeepSeek V4.1 Flash 1017`.
2. **Pre-registered selection (`3` open-weight extra arms = `1` flagship per open-weight vendor family, `<= 4` models, strictly `<= 900` total gateway HTTP calls):**
   - Arm 1 (`open-weight extra arm`): **`Kimi K3`** (Moonshot AI, `225` requests).
   - Arm 2 (`open-weight extra arm`): **`GLM 5.3`** (Zhipu AI flagship, `225` requests; mechanical smoke-only fallback to `GLM 5.3 Flash` *if and only if* `GLM 5.3` fails HTTP/JSON on the `2`-request smoke test).
   - Arm 3 (`open-weight extra arm`): **`DeepSeek V4.1 Flash 1017`** (DeepSeek, `225` requests).
   - **Call budget (`<= 900` strict ceiling):** `3 × 225 = 675` base completion calls (`2`-request smoke test per model is persisted in the resumable request-ID log so those `2` requests are reused, not repeated), plus at most `1` bounded retry per failed/unparsable request, enforced by a hard in-process counter **`MAX_TOTAL_GATEWAY_CALLS = 850`** (`<= 900` including `/v1/models` and retries).

## 3. Hypotheses (fixed before any `/v1/chat/completions` call)

- **H1 (positive old-cohort leniency bias generalizes to open-weight extra arms):** Every completed (`>= 214/225` valid integer `0..5` parses) `"open-weight extra arm"` exhibits positive mean signed bias (`mean(judge) - mean(human) > 0` on `0..5`) on the `75` old outputs (`25` tasks) with `95%` task-cluster bootstrap interval strictly `> 0` (`lower_95 > 0`).
- **H2 (uncalibrated 3-repeat open-weight extra arms do not beat the old-set leave-one-task-out constant, and frontier `Claude Opus 5.5` achieves lower or equal `RPS`):**
  1. Under Experiment 38's exact `3`-repeat smoothed histogram protocol (`eps = 1e-6`), `0/3` `"open-weight extra arm"` models beat the old-set leave-one-task-out human marginal constant (`RPS = 0.1826`; "beats" = paired `dRPS` `95%` task-cluster CI `< 0` AND `dCE <= 0` AND `dTVD <= 0`).
  2. Frontier `Claude Opus 5.5` (`cached H2` `RPS = 0.1793` / `5`-fold `Ordinal` post-calibrated `RPS`) achieves lower point `RPS` on the `75` old outputs than every `"open-weight extra arm"`, OR if an `"open-weight extra arm"` achieves lower point `RPS`, we report that upside plainly.

## 4. Metrics, Exact Experiment 38 Table Parity, & SHA-256 Pins

1. **Primary table (exact Experiment 38 Old-75 table structure, `RPS`, `CE`, `TVD` first; `Spearman`/`Pearson` secondary at the end):**
   Columns: `Judge` (with `" (open-weight extra arm)"` suffix on every open-weight model), `Old-set harness`, `RPS [95%]`, `CE [95%]`, `TVD [95%]`, `dRPS vs constant [95%]`, `dCE`, `dTVD`, `Mean judge / human`, `Bias judge − human [95%]`, `ICC(A,1)`, `Spearman`, `Pearson` (`10,000` task-cluster bootstrap draws over the `25` old tasks, `seed = 20261127`).
2. **Secondary post-calibrated table (`5`-fold task-CV `Ordinal` on `cv5_fold`, `25` old tasks, `75` items):** Compares smooth `6`-class cumulative-logit calibration (`objective = "rps"`, `alpha = 0.1`) of each `"open-weight extra arm"` (`3`-repeat mean score) and the `3`-model open-weight ensemble against frontier `H2_astra` and `H2_opus`.
3. **SHA-256 pins:**
   - Source `items.jsonl`: `/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test/inputs/items.jsonl`, SHA-256 `ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c`
   - Rendered `225`-request H2 JSONL (`/tmp/exp45_requests_h2_old75_r3.jsonl`, rendered at runtime and deleted after verification — never committed to public Git): SHA-256 **`d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483`**
   - `DEV_HISTORY_445` ratings (`artifacts_11-27-2026.csv`): `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`
   - Cached frontier H2 scores (`judge_scores_h2_11-26-2026.csv`): `1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3`

## 5. Exact Pass/Fail Rule, Falsifier, Completeness Gate, Security, and Cost

- **What counts as "beats":** Paired `dRPS` `95%` task-cluster bootstrap CI strictly `< 0` AND point `dCE <= 0`, `dTVD <= 0`.
- **Completeness & missingness policy:** Target `225/225` valid integer `final_score_0_5 in {0..5}` parses per model (`>= 214/225 = 95%` minimum completeness gate per arm). Every HTTP error, timeout, or unparsable response is logged in `results/raw_old75_gw_<slug>.jsonl` and listed explicitly in `results.md` (never dropped silently). For any artifact with `< 3` but `>= 1` valid repeats, its histogram uses the observed valid repeats and is flagged; if `0` valid repeats occur on an artifact after `1` retry, impute the leave-one-task-out training marginal rather than dropping the artifact so the `75/75` denominator is preserved, and report exact counts. If the gateway fails across arms, write a **`SKIPPED`** `results.md` with the exact HTTP/gateway error.
- **Falsifier & verdict rule:**
  - If any `"open-weight extra arm"` beats the old-set leave-one-task-out constant (`H2.1` falsified): **`OPEN-WEIGHT EXTRA ARM BEATS CONSTANT (diagnostic)`**.
  - Else if `H1 = TRUE` and `H2 = TRUE` on all completed arms: **`PASS — POSITIVE BIAS GENERALIZES TO OPEN-WEIGHT EXTRA ARMS; FRONTIER OPUS LEADS RPS (diagnostic)`**.
  - Else (e.g., an open-weight arm has `lower_95 <= 0` on bias or beats Opus on point `RPS` without beating the constant): **`MIXED — OPEN-WEIGHT EXTRA ARM BIAS OR RANKING DIVERGES FROM FRONTIER (diagnostic)`** (state plainly which hypothesis clause failed).
- **Key & privacy security:** Unset `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, `XAI_API_KEY` before all commands; read `~/keys/stanford_stair_bm_gateway_key.txt` inside Python memory only; never print, log, or write the key; never write prompts or old solver source code into repo files.
- **Cost:** `$0.00` extra spend (institutional Stanford AI Gateway allocation; `<= 850` total HTTP calls `< 900` cap).
