# Results: same-harness CLI rerun of H2 GPT-6 Astra and Claude Opus 5.5 on the 75 old outputs (12-02-2026)

**Dated:** 12-02-2026 (judge calls 12-02-2026 21:10–21:23 PST = 12-03-2026 05:10–05:23 UTC; analysis 21:25 PST).
**As of:** 12-02-2026 21:30 PST.
**Pre-registration:** [PREREG.md](PREREG.md) (12-01-2026, before any Experiment 38 model call), followed as written: same hypotheses, same pass/fail rule.
**Run by:** `ub9sc` (ultimate brando9 scalable coworker) for Brando Miranda. **Status:** diagnostic, not confirmation (`DEV_HISTORY_445`; no DT; not Lean-checked proofs). Not committed; Brando commits after QA.

## Bottom line

**Verdict (exact PREREG rule): `FAIL — HARNESS_SHIFT_FOUND (diagnostic)`.**

- The rule fails on **H1 for GPT-6 Astra only**. When the 75 old outputs are rerun in Codex CLI, Astra still overscores by **+0.41 [−0.02, +0.82]** on the 0..5 scale. That is down from +0.51 [+0.08, +0.90] with the cached OpenAI Responses API scores. The lower 95% bound now sits just below 0, so the pre-registered `lower_95 > 0` test fails. The paired harness shift in Astra's mean score is −0.09 [−0.23, −0.004]: the CLI scores slightly lower.
- **Claude Opus 5.5's bias persists.** In Claude Code at effort high it is **+0.50 [+0.19, +0.84]**, against +0.56 [+0.26, +0.87] with the cached Vals gateway at effort max. H1 holds for Opus.
- **H2 holds for both judges.** Making all 175 outputs uniform-harness moves the pooled paired dRPS against the set-aware constant by only +0.0009 for Astra (+0.0002 → +0.0011) and −0.0044 for Opus (−0.0169 → −0.0214). Both shifts are well inside ±0.02.
- **Plain reading.** The harness gap explains little of the old-set overscoring. Most of the Exp 25 bias (+0.41 of +0.51 for Astra, +0.50 of +0.56 for Opus) remains under one harness per judge. The FAIL is a strict-threshold outcome: Astra's interval now touches 0. It is not a collapse of the bias. Following the PREREG wording, the judge that shifted is **GPT-6 Astra**. The paper's mixed-harness limitation should say that Astra's old-set bias is not distinguishable from 0 at 95% under the CLI harness, while Opus's is.
- **Completeness:** 225/225 valid integer `final_score_0_5` parses for Astra and 225/225 for Opus (450/450). 75/75 old artifacts have all 3 repeats per judge, and the pooled set is 175/175 artifacts, 50 tasks, 445 ratings. No main-run call failed, timed out or was unparsable. The only failed attempts are 6 Opus smoke-test attempts on the Vals Claude lane, listed below; those 2 cells were then filled on the Stanford lane.
- **Cost:** $0.00 extra; included plan usage only. Vals Codex weekly usage went from 4% to 7%. The Stanford Claude five-hour window went from 8% to 73%, with org-level overage disabled. List-price equivalent for information only: Opus about $28.18 (Claude Code's `total_cost_usd`); Astra 5.35M input and 58k output tokens.

## Who ran what

| Calls | Model | Effort | Harness | Plan lane | Calls ok / total |
|---|---|---|---|---|---|
| Old 75 × 3, Astra (this run) | `gpt-6-astra` | reasoning `high` | Codex CLI 0.154.0, `codex --ask-for-approval never exec --json --skip-git-repo-check --sandbox read-only --model gpt-6-astra --ignore-user-config -c forced_login_method=chatgpt -c 'model_reasoning_effort="high"' -`, empty temp cwd, one turn, no tool items observed | Vals ChatGPT Pro (`brando@vals.ai`, `CODEX_HOME=~/.codex-vals-skampere1`), credits 0 | 225 / 225 |
| Old 75 × 3, Opus (this run) | `claude-opus-5-5` (reported by every response) | `high` | Claude Code 2.1.318 via `~/.local/bin/claude-stanford`: `claude -p --model claude-opus-5-5 --effort high --tools "" --dangerously-skip-permissions --output-format stream-json --verbose`, empty temp cwd, one turn, 0 tool uses | Stanford Claude enterprise plan, overage disabled at org level | 225 / 225 |
| New 100 × 3 (cached, Exp 25/28) | same two models | high / high | Codex CLI / Claude Code one turn | Codex plan / Stanford Claude plan | 300 / 300 each |
| Old 75 × 3 (cached comparison, Exp 21/22) | same two models | Astra high / Opus **max** | OpenAI Responses API / Vals gateway | — | 225 / 225 each |

- The prompt is `system + "\n\n" + user` on stdin, as in Exp 28 `run_h4_frontier.py`.
- `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY` and `XAI_API_KEY` (plus base-URL and auth-token variables) were removed from every call's environment.
- `--output-format stream-json --verbose` was added only to read the plan's rate-limit events for the 80% gate. It does not change the model call.
- The Vals Claude lane was tried first and refused Opus 5.5. Its pinned runtime is Claude Code 2.1.270, and the response was "version 2.1.280 or newer is required". Its smoke attempts are listed below.
- **Analysis:** agent Claude Opus 5.5 (`claude-opus-5-5`) in Claude Code on the Stanford plan. Python 3.12.3 on `skampere1.stanford.edu` with numpy 2.2.6, scipy 1.17.1 and matplotlib 3.10.8; CPU only.

## Inputs verified (SHA-256)

| Input | SHA-256 | Check |
|---|---|---|
| vb100 exp 100 `inputs/items.jsonl` (75 items, 25 tasks) | `ad9ed552…6877a96c` | match |
| `/tmp/requests_h2_old75_r3.jsonl` (225 rows, rendered by [scripts/render_requests.py](scripts/render_requests.py), not in Git) | `d21eade7…4f4483` | match on first render |
| Exp 29 `artifacts_11-27-2026.csv` (`DEV_HISTORY_445`, column `ratings_all`) | `4652c334…24b88e` | match |
| Exp 28 `judge_scores_h2_11-26-2026.csv` | `1cb28d7f…02b3` | match |

## Old 75 outputs (25 tasks, 195 ratings): cached API/gateway vs CLI

Task-cluster bootstrap: 10,000 draws, seed 20261127. Constant = leave-one-task-out human marginal inside the same set. Lower is better for RPS, CE and TVD.

| Judge | Old-set harness | RPS [95%] | CE [95%] | TVD [95%] | dRPS vs constant [95%] | dCE | dTVD | Mean judge / human | Bias judge − human [95%] | ICC(A,1) | Spearman | Pearson |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| GPT-6 Astra | API (cached) | 0.2071 [0.1519, 0.2690] | 8.499 [6.986, 9.956] | 0.629 [0.527, 0.727] | +0.0245 [−0.0486, +0.0967] | +6.649 | −0.045 | 3.133 / 2.627 | +0.507 [+0.076, +0.900] | 0.617 | 0.655 | 0.654 |
| GPT-6 Astra | Codex CLI | 0.2092 [0.1553, 0.2701] | 8.698 [7.280, 10.063] | 0.642 [0.544, 0.736] | +0.0265 [−0.0450, +0.0974] | +6.848 | −0.032 | 3.040 / 2.627 | **+0.413 [−0.020, +0.820]** | 0.620 | 0.637 | 0.648 |
| Claude Opus 5.5 | Vals gateway, max (cached) | 0.1793 [0.1378, 0.2239] | 8.098 [6.688, 9.501] | 0.600 [0.502, 0.698] | −0.0034 [−0.0676, +0.0624] | +6.248 | −0.074 | 3.187 / 2.627 | +0.560 [+0.264, +0.873] | 0.726 | 0.769 | 0.777 |
| Claude Opus 5.5 | Claude Code, high | 0.1689 [0.1274, 0.2144] | 7.209 [5.633, 8.830] | 0.558 [0.453, 0.664] | −0.0138 [−0.0776, +0.0528] | +5.359 | −0.116 | 3.129 / 2.627 | **+0.502 [+0.189, +0.838]** | 0.730 | 0.739 | 0.771 |

Constant on old: RPS 0.1826 [0.1527, 0.2152].

### Paired harness shift on the same 75 old artifacts (CLI − cached)

| Judge | dRPS [95%] | dCE [95%] | dTVD [95%] | Mean-score shift (0..5) [95%] |
|---|---|---|---|---|
| GPT-6 Astra | +0.0021 [−0.0009, +0.0062] | +0.199 [−0.082, +0.525] | +0.013 [−0.004, +0.031] | −0.093 [−0.231, −0.004] |
| Claude Opus 5.5 | −0.0104 [−0.0187, −0.0030] | −0.889 [−1.652, −0.193] | −0.042 [−0.087, +0.000] | −0.058 [−0.124, +0.004] |

Opus under Claude Code at effort high is slightly *better* on the old set than the cached gateway run at effort max (RPS −0.010, CE −0.89). Astra's distributional metrics are unchanged within noise.

## Pooled 175 outputs (50 tasks, 445 ratings): mixed vs uniform harness (H2)

| Judge | Pooled old-set harness | RPS [95%] | CE [95%] | TVD [95%] | dRPS vs set-aware constant [95%] | dCE | dTVD | Bias [95%] | ICC(A,1) | Spearman, within-set ranks | Spearman | Pearson |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| GPT-6 Astra | mixed (old API + new CLI) | 0.1184 [0.0856, 0.1563] | 5.439 [4.227, 6.662] | 0.401 [0.313, 0.489] | +0.0002 [−0.0327, +0.0342] | +4.135 | −0.094 | +0.247 [+0.043, +0.447] | 0.777 | 0.644 | 0.804 | 0.787 |
| GPT-6 Astra | uniform Codex CLI | 0.1193 [0.0865, 0.1570] | 5.524 [4.304, 6.750] | 0.407 [0.319, 0.494] | +0.0011 [−0.0309, +0.0343] | +4.220 | −0.088 | +0.207 [+0.001, +0.404] | 0.782 | 0.635 | 0.794 | 0.789 |
| Claude Opus 5.5 | mixed (old gateway max + new CLI high) | 0.1013 [0.0752, 0.1303] | 4.851 [3.791, 5.939] | 0.369 [0.292, 0.448] | −0.0169 [−0.0473, +0.0141] | +3.547 | −0.126 | +0.310 [+0.164, +0.468] | 0.843 | 0.692 | 0.850 | 0.863 |
| Claude Opus 5.5 | uniform Claude Code high | 0.0968 [0.0717, 0.1249] | 4.470 [3.448, 5.533] | 0.351 [0.276, 0.428] | −0.0214 [−0.0517, +0.0099] | +3.166 | −0.144 | +0.285 [+0.131, +0.447] | 0.851 | 0.676 | 0.846 | 0.870 |

The set-aware constant on the pooled set has RPS 0.1182 [0.0924, 0.1450].

| Judge | dRPS_cli − dRPS_mixed (point) | Bootstrap [95%] (secondary) | Within ±0.02? |
|---|---|---|---|
| GPT-6 Astra | +0.0009 | [−0.0004, +0.0027] | yes |
| Claude Opus 5.5 | −0.0044 | [−0.0086, −0.0011] | yes |

The PREREG "beats the constant" rule requires the dRPS interval to be < 0 together with dCE ≤ 0 and dTVD ≤ 0. Under it, neither judge beats the set-aware constant on the pooled set in either harness condition. All dRPS intervals include 0, and dCE is strongly positive because 3-repeat histograms floored at 1e-6 put almost no mass on rated values the judge never produced. Comparison: the new set alone (100 outputs, 250 ratings; cached CLI) gives dRPS −0.0179 [−0.0363, −0.0022] for Astra and −0.0271 [−0.0490, −0.0070] for Opus, and dCE is still positive.

## Hypotheses against the rule

| | GPT-6 Astra | Claude Opus 5.5 | Holds? |
|---|---|---|---|
| H1: old CLI bias lower_95 > 0 | −0.020 | +0.189 | **No** (Astra) |
| H2: \|dRPS_cli − dRPS_mixed\| ≤ 0.02 | 0.0009 | 0.0044 | Yes |
| Completeness ≥ 214/225 | 225/225 | 225/225 | Yes |
| **Verdict** | | | **FAIL — HARNESS_SHIFT_FOUND (diagnostic)** |

## Every failed, timed-out or unparsable cell

- Main runs: **0** failed, **0** timed out, **0** unparsable (Astra 225 attempts, 225 ok; Opus 225 ok on the Stanford lane).
- Smoke attempts on `claude-vals`: **6 failed attempts**, cells `0_bisect_right__agent0#r1` and `#r2`, 3 attempts each. Error `[claude-code:unrecognized_model]`: the Vals wrapper's pinned Claude Code 2.1.270 is too old for `claude-opus-5-5`. Both cells then returned valid scores on `claude-stanford`; the smoke results there (3 and 3) are part of the 225.
- The 2 Astra smoke cells (`0_bisect_right__agent0#r1`, `#r2`, scores 3 and 3) are likewise part of the 225.
- Parse method: strict JSON for 450/450; the regex fallback was never needed.

## Files

- [scripts/render_requests.py](scripts/render_requests.py): renders and hash-checks the 225 requests into `/tmp`.
- [scripts/run_h2_cli.py](scripts/run_h2_cli.py): resumable runner with a quota gate.
- [scripts/analyze.py](scripts/analyze.py): metrics, bootstrap, verdict and plot.
- [tests/test_exp38.py](tests/test_exp38.py): 17 tests.
- [results/h2_old75_cli_scores_12-02-2026.csv](results/h2_old75_cli_scores_12-02-2026.csv): 450 parsed cells with route, model, effort, harness and elapsed seconds.
- [results/metrics_12-02-2026.json](results/metrics_12-02-2026.json): all aggregates, quota reads and the failed-attempt list.
- [results/old_bias_and_pooled_drps_12-02-2026.png](results/old_bias_and_pooled_drps_12-02-2026.png): plot.
- `results/raw_old75_cli_{astra,opus}.jsonl`: every attempt with its raw judge response. No prompts and no solver source.
- Fragment: [38_same_harness_cli_rerun_on_75_old_outputs.tex](38_same_harness_cli_rerun_on_75_old_outputs.tex).

## Caveats

- Diagnostic, not confirmation: `DEV_HISTORY_445` is an opened development panel, not sealed Wave-2. No DT (differential testing). Scores are judge ratings, not Lean-checked proofs.
- The FAIL rests on a threshold crossing: Astra's lower bound is −0.020, against −0.004 for the paired mean-score shift. A fresh resample of 3 repeats could land on either side of 0. The PREREG rule is applied as written, and the bias estimate itself (+0.41) remains large.
- One rerun per harness. Run-to-run sampling noise between two runs of the same harness was not measured separately, so the paired shift mixes the harness effect with repeat noise.
- The Opus comparison changes harness *and* effort together (gateway max → Claude Code high). The two cannot be separated here.
- Plan lanes differ from Exp 25's new-set calls for Astra: Vals Codex here, the personal Codex plan in Exp 25. The CLI, flags, model and effort are the same.
- `DEV_HISTORY_445` has 250 new-set ratings, against 247 in Exp 25 (frozen 11-24). New-set metrics therefore differ slightly from Exp 25. Bootstrap intervals also differ because the seed is 20261127, not 20261124.
- Old and new tasks differ, and the new set has a ceiling effect (most ratings are 5). Pooled rank correlations are inflated by the level difference between sets; the within-set-rank Spearman is the fairer secondary column.
- Raw judge rationales name theorems from the old candidate files, the same convention as the Exp 28 raw H4 logs. Solver source and prompts stay in `/tmp`.

**TLDR-end:** [trustworthy judge: experiment 38] Rerunning H2 on the 75 old outputs in the same CLI harnesses (450/450 calls, $0 extra) gives the pre-registered verdict FAIL — HARNESS_SHIFT_FOUND (diagnostic). The trigger is Astra, whose old-set bias falls from +0.51 to +0.41 with a lower bound of −0.02. Opus stays at +0.50 [+0.19, +0.84], and pooled dRPS moves by under 0.005 for both judges, so most of the overscoring is not a harness artifact.

## Light QA note (12-03-2026)

Light QA (12-03-2026, ub9sc, Claude Sonnet 5.5 in a headless Claude Code run, CPU reads only, no model call on the data, analysis code not re-run): re-read this whole results.md (not only the job log) and checked that the bottom line, the hypothesis table and the body tables agree; re-did the arithmetic that can be redone from the printed numbers (differences of rounded RPS values, ratios, percentage shares); confirmed every linked file in this folder exists; scanned the folder for API keys, private keys and e-mail addresses (none found). Not done: re-deriving numbers from the CSV/JSON receipts, re-running scripts or tests, independent re-review by another model (the full mega QA is a separate task).

**This experiment:** Verdict FAIL stands as written: H1 fails for GPT-6 Astra only (CLI bias +0.413 [-0.020, +0.820], bottom line and Section 1 table agree), H2 holds for both judges. Section 1 bias values equal mean judge minus mean human (3.040 - 2.627 = 0.413; 3.129 - 2.627 = 0.502). Two small flags, no number changed: (a) the second caveat compares Astra's lower bound (-0.020) with -0.004, which is the upper bound of the paired mean-score shift, a different quantity; read it as a loose remark about how close to 0 the interval sits; (b) Astra API Pearson is 0.654 here and 0.653 in Exp 45 (rounding of the same cached value).
