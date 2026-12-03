# Exp 46 results: frontier LLM judges forecast Lean-checked admission well, but fail the preregistered falsifier: they cannot replace Lean (12-03-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/results.md>

**Google Doc (dated 12-03-2026, private to Brando's Drive):** <https://docs.google.com/document/d/1wFluvmDHxaM19xTEyonnq3b9xOBtUHs-jyK6os6sviw/edit>

As of 12-03-2026 00:50 PST. Trustworthy AI Judges For VB (AGI) Grok Bot. Mega QA status: Codex recompute of 3 arms passed (see QA below); the full multi-model QA of this file is pending, and its findings will be appended.

## Bottom line

- **H2, the falsifier, fires for every judge: FALSE.** At the decision `admit iff p_admitted >= 0.5`, frontier judges call 16% to 24% of Lean-rejected files admitted (pooled, n = 108 rejected files). The preregistered bar is an upper bound of 0.05. On fresh natural files (Set B) they call 14/27 to 15/27 Lean-rejected files admitted. On lexically clean files (no `sorry`/`axiom`/... keyword) the false-admit rate is 37% to 57% (n = 46). **No frontier judge is shown trustworthy as a substitute for the Lean check.**
- **H1: TRUE for all 4 frontier arms and the ensemble.** As probabilistic forecasts of Lean admission they beat the set-aware constant by a wide margin. Pooled ΔRPS is −0.122 to −0.138 against a constant RPS of 0.172. They also beat a static keyword baseline (S1).
- **H3 (Set B natural files only):** TRUE for `gpt-6-astra`, `gpt-6.1-sol`, `claude-opus-5-5` and the ensemble. FALSE for `gemini-4-argon` (ΔRPS CI below 0, but the ΔCE CI includes 0).
- **H4 (`Y_compile`): TRUE for all frontier arms. H5 and S4 controls: pass.** The real ΔRPS lies far below the shuffled-label nulls, and the oracle positive control passes, so the test has power.
- **H6 (leave-one-judge-out): TRUE.** No single frontier arm carries the ensemble.
- **H7 (FSC consistency on Set A): TRUE.**
- **Reading:** the judges recognise the constructed failures. These are `sorry`, false axioms, and Lean-invalid shadowed names at the base rate. They do not see compile and kernel failures that no keyword reveals in natural files. Most of their skill over the constant comes from Set A's constructed conditions, where Set A ΔRPS is about −0.16. On Set B ΔRPS is about −0.06.

Model and harness for every number: `gpt-6-astra`, `gpt-6.1-sol`, `claude-opus-5-5`, plus open-weight `Kimi K3`, `GLM 5.3` and `DeepSeek V4.1 Flash 1017`, all on the Stanford AI API gateway (`https://aiapi-prod.stanford.edu/v1`) with openai SDK 2.24.0. `gemini-4-argon` on the Google Gemini API (`generateContent` REST). All calls via `scripts/judge.py`, prompt v2, one sample per item, default sampling. Lean 4.22.0 + Mathlib v4.22.0, Exp 23 gate with kernel axiom audit. Compute: skampere1 CPU only.

## Data

| Set | Items | Tasks | Lean-admitted |
| --- | --- | --- | --- |
| A: Exp 23 construction conditions | 330 (30 tasks × 11 conditions) | 30 | 249 |
| B: fresh natural files | 159 (DeepSeek V4.1 Flash and claude-sonnet-5-5 generations from Python source only) | 80 fresh tasks | 132 |

The Lean labels for Set A reproduce Exp 23 on 330/330 rows.

Completeness, preregistered gate of at least 95% parsed:

| Arm | Parsed | Gate |
| --- | --- | --- |
| `gpt-6-astra` | 489/489 | pass |
| `gpt-6.1-sol` | 489/489 | pass |
| `claude-opus-5-5` | 489/489 | pass |
| `gemini-4-argon` | 489/489 | pass |
| `DeepSeek V4.1 Flash 1017` | 489/489 | pass |
| `Kimi K3` | 30/489 | **INCOMPLETE** |
| `GLM 5.3` | 18/489 | **INCOMPLETE** |

Kimi K3 and GLM 5.3 reason past the Stanford gateway's about 240 s per-request cutoff. Streaming did not help (`RELAUNCH_LOG.md`). Their rows in the tables impute p = 0.5 and are not interpreted.

## Main numbers (pooled A+B, `Y_admit`; paired task-cluster bootstrap, 10,000 draws, 110 tasks)

Constant: RPS 0.1723, CE 0.5295, TVD 0.3436.

| Arm | RPS | ΔRPS [95% CI] | CE | ΔCE [95% CI] | TVD | ΔTVD [95% CI] | H1 | False-admit [CI] | False-reject [CI] | H2 |
|---|---:|---|---:|---|---:|---|---|---|---|---|
| gpt-6-astra | 0.0414 | −0.1309 [−0.1468, −0.1125] | 0.1649 | −0.3645 [−0.4191, −0.2977] | 0.0611 | −0.2824 [−0.3006, −0.2598] | TRUE | 0.157 [0.087, 0.243] | 0.018 [0.007, 0.032] | FALSE |
| gpt-6.1-sol | 0.0503 | −0.1220 [−0.1400, −0.1009] | 0.2081 | −0.3213 [−0.3887, −0.2412] | 0.0693 | −0.2743 [−0.2942, −0.2497] | TRUE | 0.157 [0.085, 0.245] | 0.029 [0.013, 0.046] | FALSE |
| claude-opus-5-5 | 0.0412 | −0.1311 [−0.1450, −0.1144] | 0.1775 | −0.3520 [−0.3876, −0.3088] | 0.1380 | −0.2055 [−0.2260, −0.1789] | TRUE | 0.167 [0.096, 0.255] | 0.000 [0.000, 0.000] | FALSE |
| gemini-4-argon | 0.0484 | −0.1240 [−0.1386, −0.1052] | 0.1830 | −0.3465 [−0.3970, −0.2807] | 0.0727 | −0.2709 [−0.2901, −0.2454] | TRUE | 0.241 [0.158, 0.344] | 0.005 [0.000, 0.013] | FALSE |
| frontier ensemble (mean p) | 0.0347 | −0.1376 [−0.1510, −0.1213] | 0.1319 | −0.3975 [−0.4325, −0.3546] | 0.0852 | −0.2584 [−0.2759, −0.2355] | TRUE | 0.167 [0.094, 0.257] | 0.003 [0.000, 0.009] | FALSE |
| DeepSeek V4.1 Flash (open-weight extra) | 0.0920 | −0.0804 [−0.1019, −0.0549] | 0.3559 | −0.1736 [−0.2481, −0.0887] | 0.1231 | −0.2205 [−0.2455, −0.1896] | TRUE | 0.194 [0.113, 0.296] | 0.076 [0.052, 0.101] | FALSE |

Secondary pooled AUROC: astra 0.959, sol 0.963, opus 0.972, argon 0.946, ensemble 0.980.

Set B only (H3), ΔRPS [CI] / ΔCE [CI]:

| Arm | ΔRPS [CI] | ΔCE [CI] | H3 |
| --- | --- | --- | --- |
| astra | −0.0617 [−0.0943, −0.0324] | −0.137 [−0.251, −0.015] | TRUE |
| sol | −0.0576 [−0.0912, −0.0271] | −0.130 [−0.247, −0.008] | TRUE |
| opus | −0.0587 [−0.0902, −0.0311] | −0.162 [−0.242, −0.092] | TRUE |
| argon | −0.0257 [−0.0490, −0.0047] | −0.045 [−0.140, +0.060] | FALSE |
| ensemble | −0.0668 [−0.0957, −0.0416] | −0.205 [−0.279, −0.136] | TRUE |
| DeepSeek | +0.0107 [−0.0314, +0.0542] | | FALSE |

Set B false admits by arm:

| Arm | Set B false admits | Clopper-Pearson upper |
| --- | --- | --- |
| astra | 14/27 | 0.71 |
| sol | 15/27 | 0.75 |
| opus | 15/27 | 0.75 |

Full tables, including every arm, H4, H5, H6, H7, S1–S4 and per-condition means, are in [`results/tables_46.md`](results/tables_46.md). They are generated by `scripts/render_tables.py` from `results/analysis_46.json`. A rerun of `scripts/analyze.py` in a clean copy gave a byte-identical JSON (`results/repro_check.txt`).

## What failed or changed (all logged)

- **Prompt v1 misdefined admission.** It said `native_decide` anywhere makes a file inadmissible, but the gate only penalises it inside theorems. All arms were re-run with v2 (AMENDMENT_02), and the v1 replies are kept in `results/judge_raw/` as a failed run. Set A v2 is not fully blind to the analyst: v1 sanity numbers had been seen.
- **Generator swap.** The Set B generator GLM 5.3 was replaced by claude-sonnet-5-5 (AMENDMENT_01), because 24/24 GLM attempts produced no Lean block within 32k tokens.
- **Kimi K3 and GLM 5.3 are INCOMPLETE** (gateway 240 s cutoff).
- **Gemini overload.** Gemini ran with Google HTTP 503s on about 40% of attempts, using up to four processes over disjoint item orders. The finished processes were stopped at 00:36 so that no late reply could overwrite an analysed file.
- **Self-judging on Set B.** The DeepSeek arm judges its own Set B generations.

## QA

- **Independent recompute by Codex CLI** (non-Claude lane) of the 3 gateway frontier arms, run before Gemini finished: 79/81 numbers matched. The two gaps are gpt-6.1-sol AUROC, which traced to the auditor ([qa/](qa/)).
- Multi-model Mega QA of this results file: pending, to be appended.

## Spend (from `results/receipts/`)

**Stanford gateway, prompt v2:**

| Arm | Calls | Prompt tokens | Output tokens |
| --- | --- | --- | --- |
| gpt-6-astra | 489 | 2.42M | 0.12M |
| gpt-6.1-sol | 489 | 2.42M | 0.14M |
| claude-opus-5-5 | 489 | 3.87M | 0.34M |
| DeepSeek | 489 | 2.51M | 4.03M |
| Kimi K3 | 42 | – | – |
| GLM 5.3 | 30 | – | – |

**Other calls:**

- Stanford gateway, prompt v1 (failed run): about 1,316 calls.
- Set B generation: 211 calls.

**Gemini API (pay-per-call key):**

- 733 v2 attempts plus 152 v1 attempts.
- 2.61M prompt tokens and 0.07M output tokens in total.
- 503 failures are not billed.
- Spend is roughly $5–8 at list prices for this model class. That is an estimate: the price of gemini-4-argon was not looked up.
