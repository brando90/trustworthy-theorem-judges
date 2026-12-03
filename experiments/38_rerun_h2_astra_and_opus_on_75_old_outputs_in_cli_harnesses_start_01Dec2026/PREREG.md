# Pre-registration: Same-harness CLI rerun of H2 GPT-6 Astra and Claude Opus 5.5 on the 75 old outputs (12-01-2026)

**Doc link:** `experiments/38_rerun_h2_astra_and_opus_on_75_old_outputs_in_cli_harnesses_start_01Dec2026/PREREG.md`

**Dated:** 12-01-2026, written before any model call or script execution for Experiment 38.
**Owner:** Brando Miranda. **Prepared by:** `ub9sc` (`ultimate brando9 scalable coworker`); cold-runnable helper prompt in `plan/helpers/h3.md`.
**Status & scope:** **Pre-registered, model calls not yet executed in Stage 1. Diagnostic, not confirmation** (`DEV_HISTORY_445` old cohort under `PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md`; `no DT`, not Lean-checked proofs).

## 1. Question

In Experiment 25 (`RESULTS.md` lines 10–13, 32–33), `GPT-6 Astra` and `Claude Opus 5.5` under the `H2` prompt overscored the `75` old outputs (`25` tasks, `195` expert ratings) by `+0.51 [+0.04, +0.90]` and `+0.56 [+0.26, +0.87]` points on `0..5`, while mixing harnesses across cohorts: the `75` old outputs came from cached OpenAI Responses API (`Astra`, `high`) and Vals gateway (`Opus`, `max`) runs, whereas the `100` new outputs ran through one-turn `Codex CLI` (`Astra`, `high`) and `Claude Code` (`Opus`, `high`). When all `75` old outputs (`3` repeats each = `225` requests per judge, `450` total calls) are rerun in the **exact same CLI subscription harnesses and efforts** used on the `100` new outputs, does the old-cohort positive leniency bias persist (`intrinsic to judge + prompt + cohort`) or collapse (`caused by the API/gateway vs CLI harness/effort gap`)?

## 2. Provenance & SHA-256 Correction vs `plan/input_state.md`

- **Correction to `plan/input_state.md` line 119:** `input_state.md` cited SHA-256 `6f5999833a09cd434005ff5d0d672a3c602fdf4c29b1df58173840883cd5ad7e` (`Experiment 25 RESULTS.md` line 13) as the `75`-artifact old-set request file. Verified on `skampere1`: `6f599983...` is `/lfs/skampere1/0/brando9/at3449/pkg/requests.jsonl` (`300` requests = `100` **new** outputs × `3` repeats), **not** the `75` old outputs.
- **Verified `75`-old-output pins (generated into `/tmp/` at runtime, never committed to public Git per `experiments/archive/01_.../SOURCE_MANIFEST.json`):**
  1. Source `items.jsonl`: `/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test/inputs/items.jsonl`, SHA-256 `ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c` (`75` items, `25` tasks).
  2. Deterministic `225`-request H2 JSONL (`prompts.render("H2_human_mirror_conventions_demos", ...)` sorted by `item`, `rep in (1, 2, 3)` with keys `id, item, task, split, repeat, system, user`): SHA-256 **`d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483`**.
  3. Cached H2 scores & `DEV_HISTORY_445` human ratings for comparison:
     - `experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/judge_scores_h2_11-26-2026.csv`: `1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3`
     - `experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv`: `4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e`

## 3. Hypotheses (fixed before any Experiment 38 model call)

- **H1 (leniency bias is judge/prompt-intrinsic, not a harness artifact):** Under same-harness CLI execution (`Codex CLI` `gpt-6-astra` `high` and `Claude Code` `claude-opus-5-5` `high`, `3` repeats per old artifact), **both** judges retain positive mean signed bias (`mean(judge) - mean(human)` on `0..5`) on the `75` old outputs (`25` tasks) with 95% task-cluster bootstrap intervals strictly `> 0` (`lower_95 > 0`).
- **H2 (pooled set-aware `dRPS` stability within `±0.02`):** Replacing the `75` cached API/gateway old-set H2 histograms with the `75` CLI H2 histograms (making all `175 = 75 + 100` artifacts uniform-harness per judge) keeps each judge's `50`-task pooled paired `dRPS` against the leave-one-task-out set-aware constant within `±0.02` of the mixed-harness baseline (`|dRPS_cli - dRPS_mixed| <= 0.02` for both `Astra` and `Opus`).

## 4. Metrics, Resampling, Exact Pass/Fail Rule, Completeness Gate, Lanes, and Cost

1. **Metrics (order fixed across all tables):**
   - **Primary (first in every table, lower is better):** Normalized `RPS`, `CE` ($\epsilon = 10^{-6}$ floor), and `TVD` on `old` (`75` items / `25` tasks), `new` (`100` items / `25` tasks, cached CLI from Exp 25/28), and `pooled` (`175` items / `50` tasks), plus paired differences against the leave-one-task-out set-aware constant (`dRPS`, `dCE`, `dTVD`) and paired harness shift (`CLI - cached_API_gateway`) on the `75` old items.
   - **Secondary (never the headline):** Signed bias (`0..5`, with both means), `ICC(A,1)`, within-set and pooled `Spearman`, and `Pearson`.
2. **Resampling:** Task-cluster bootstrap resampling whole tasks (`25` old, `50` pooled), **`10,000` draws**, **`seed = 20261127`**.
3. **What counts as "beats":** Paired `dRPS` 95% task-cluster bootstrap CI strictly `< 0` AND point `dCE <= 0`, `dTVD <= 0`.
4. **Completeness gate:** `225/225` valid integer `final_score_0_5 in {0..5}` parses for `Astra` and `225/225` for `Opus` (`450/450` total). Every failed, timed-out, or unparsable call must be logged in the receipt and listed explicitly in `results.md` (never dropped silently). If fewer than `95%` (`< 214/225`) succeed on either judge after bounded retries across eligible subscription lanes, mark `INCOMPLETE_BLOCKED` rather than reporting partial denominators as complete.
5. **Exact pass and fail rule:**
   - **`PASS — BIAS_INTRINSIC (diagnostic)`** if `H1` (`lower_95 > 0` on old-set bias for both `Astra` and `Opus`) and `H2` (`|dRPS_cli - dRPS_mixed| <= 0.02` for both) hold on complete (`>= 95%`, target `100%`) runs.
   - **`FAIL — HARNESS_SHIFT_FOUND (diagnostic)`** if either judge's old-set bias 95% CI includes or falls below `0`, or `|dRPS_cli - dRPS_mixed| > 0.02`; report plainly which judge shifted and scope the paper's mixed-harness limitation accordingly.
6. **Hardware, lanes, and cost:** Run on `skampere1` with `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, and `XAI_API_KEY` unset before every CLI call. Subscription route priority: **Vals and Stanford accounts first** (`vals-codex` / `codex-vals`, `codex-su`, `claude-vals`, `claude-stanford`), then personal (`codex`, `claude-personal`), respecting the 80% weekly plan ceiling. Direct spend: **`$0.00`** (included plan usage only; no paid API calls).
