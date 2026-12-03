# Exp 47 results: the one complete open-weight judge is clearly worse than the frontier ensemble at forecasting Lean admission; two open-weight arms could not be run to completion (12-03-2026)

> **Relabeled 12-03-2026 (ub9sc, Brando's goal statement 08:26-08:33 PT): OFF-TARGET, context only.** This experiment asks whether a judge predicts whether Lean admits a file. The project is a formal-spec judge (does a judge catch false, inconsistent, vacuous or incomplete specs, against VeriBench gold specs and human ratings); Lean admission is not a target and this result is never the headline. Numbers below are unchanged.

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/47_open_weight_vs_frontier_api_judges_on_the_same_lean_checked_veribench_files_start_02Dec2026/results.md>

**Google Doc (dated 12-03-2026, private to Brando's Drive):** <https://docs.google.com/document/d/1aWQdNmsfVbKSpiV0qOd41FUUlrGm9dHAGrdmrPiewX4/edit>

As of 12-03-2026 00:50 PST (Mega QA fixes applied: [../46_.../qa/megaqa_results_12-03-2026.md](../46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/qa/megaqa_results_12-03-2026.md); all three reviewers PASS-WITH-FIXES). Trustworthy AI Judges For VB (AGI) Grok Bot. Same items, Lean labels, prompt v2, single-sample protocol and API harness as [Exp 46](../46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/results.md). The calls are shared with Exp 46. 

## Bottom line

- **H1 (frontier ensemble beats every open-weight arm; CI lower bound of dRPS(open − ensemble) > 0):**
  - TRUE for `DeepSeek V4.1 Flash 1017`: +0.0573 [+0.0388, +0.0777] pooled, n = 489, 110 tasks.
  - INCOMPLETE for `Kimi K3` (30/489 parsed) and `GLM 5.3` (18/489 parsed). The Stanford gateway cuts requests at about 240 s, and these models reason past it. The overall H1 is therefore **not decided**.
- **H2 (best open-weight within ±0.01 RPS of best frontier): INCOMPLETE over the preregistered roster. Restricted to complete arms, it is FALSE (descriptive, selection-affected).**
  - Best open-weight is DeepSeek, RPS 0.0920. Best single frontier is claude-opus-5-5, RPS 0.0412.
  - DeepSeek − opus = +0.0507 [+0.0316, +0.0721], far outside ±0.01. The selection of "best" is affected by this same data, and is labelled so.
- **H3 (Set A only, no self-judging): INCOMPLETE overall.**
  - TRUE for DeepSeek: +0.0475 [+0.0277, +0.0685], n = 330, 30 tasks.
  - INCOMPLETE for Kimi K3 (8.8% of Set A parsed) and GLM 5.3 (5.2%).
- The open-weight arm still beats the constant on pooled data (Exp 46: ΔRPS −0.0804 [−0.1019, −0.0549]). It does not beat it on Set B (+0.0107 [−0.0314, +0.0542]) or on `Y_compile`. Like every complete arm, it fails the Exp 46 H2 falsifier: false-admit 0.194, false-reject 0.076.

Models and harness: open-weight extra arms `DeepSeek V4.1 Flash 1017`, `Kimi K3` and `GLM 5.3`, served on the Stanford AI API gateway (openai SDK 2.24.0, `scripts/judge.py` in Exp 46, max_tokens 48k). Frontier arms as in Exp 46. Compute: skampere1 CPU. No local vLLM arm was run (no GPU used).

## Pairwise table (pooled A+B, `Y_admit`; open − frontier; positive = open-weight worse)

| Pair | dRPS [95% CI] | dCE [95% CI] | dTVD [95% CI] |
|---|---|---|---|
| DeepSeek − gpt-6-astra | +0.0506 [+0.0313, +0.0714] | +0.1909 [+0.1170, +0.2701] | +0.0619 [+0.0424, +0.0839] |
| DeepSeek − gpt-6.1-sol | +0.0417 [+0.0212, +0.0643] | +0.1477 [+0.0694, +0.2287] | +0.0537 [+0.0333, +0.0767] |
| DeepSeek − claude-opus-5-5 | +0.0507 [+0.0316, +0.0721] | +0.1784 [+0.1057, +0.2574] | −0.0150 [−0.0345, +0.0057] |
| DeepSeek − gemini-4-argon | +0.0436 [+0.0227, +0.0650] | +0.1729 [+0.0918, +0.2521] | +0.0504 [+0.0289, +0.0722] |
| DeepSeek − frontier ensemble | +0.0573 [+0.0388, +0.0777] | +0.2239 [+0.1531, +0.2989] | +0.0378 [+0.0194, +0.0580] |

The Kimi K3 and GLM 5.3 rows are in `../46_.../results/tables_46.md`. They impute p = 0.5 for more than 90% of items and are not interpreted.

The Set A-only numbers are in `results/exp47_setA.json`, produced by `scripts/exp47_setA.py` with Exp 46's frozen `load`/`scores`/`boot` functions.

## Caveats

- DeepSeek generated half of Set B and so judges its own files there. The Set A result (H3) avoids this, and it agrees with the pooled result.
- "Open-weight vs frontier" here is one open-weight model. Kimi K3 and GLM 5.3 need either a host without the 240 s cutoff or a local vLLM run.
