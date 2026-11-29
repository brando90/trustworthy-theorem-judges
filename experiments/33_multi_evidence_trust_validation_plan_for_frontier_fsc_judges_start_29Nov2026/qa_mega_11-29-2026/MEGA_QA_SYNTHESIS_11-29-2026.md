# Mega QA Synthesis — Experiment 33 (formerly 32, 11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mega_11-29-2026/MEGA_QA_SYNTHESIS_11-29-2026.md>

**TLDR:** Completed 3-stage Mega QA ledger against base commit `10b4535c0ecae90c0189dcbebda25e614028307b` across this trust-validation plan (drafted under number `32` during QA and cleanly renumbered to `33` after syncing onto `origin/main` commit `0235691`) and `experiments/README.md`. All findings across Stage 1 (`0/12/4`), Stage 2 (`0/1/3`), and Stage 3 (`0/5/4`, fresh Codex `ultra` substitute after Claude CLI OAuth expiry) were reconciled and verified deterministically before commit.

**Date:** 11-29-2026
**QA Base Commit:** `10b4535c0ecae90c0189dcbebda25e614028307b`

## Stage ledger

| Stage | Harness / Client | Model & Effort | Target Commit / Tree | Verdict (Crit / Maj / Min / Structural) | Report |
| --- | --- | --- | --- | --- | --- |
| **Stage 1** | `codex exec` | `gpt-6-astra` / `ultra` | `10b4535c..pre-fix` | **FAIL** (`0 / 12 / 4 / NEEDS_WORK`) — all reconciled before Stage 2 | [stage1_codex_astra_ultra.md](stage1_codex_astra_ultra.md) |
| **Stage 2** | `agy --mode plan` | `gemini-pro-orchestrator` (`Carbon High`) | `10b4535c..stage2-tree` | **FAIL** (`0 / 1 / 3 / PASS`) — all reconciled before Stage 3 | [stage2_agy_carbon_orchestrator.md](stage2_agy_carbon_orchestrator.md) |
| **Stage 3 (Attempt 1)** | `claude -p` | `claude-fable-5-1` / `max` | `10b4535c..stage3-tree` | **AUTH ERROR** (`loggedIn: false` across `~/.claude`, `~/.claude-vals`, `~/.claude-su`; no API key fallback) | Logged in Stage 3 |
| **Stage 3 (Attempt 2)** | `codex exec` (fresh context substitute) | `gpt-6-astra` / `ultra` | `10b4535c..stage3-tree` | **FAIL** (`0 / 5 / 4 / PASS`) — all `5` Maj + `4` Min fixed & verified deterministically below | [stage3_codex_astra_ultra_fresh.md](stage3_codex_astra_ultra_fresh.md) |

## Reconciled changes after Stage 3

- Separated Pillar 3 Stratum 2’s **operational anti-gaming gate** (`<= 3.0/5` and `>= 1.0` drop below `faithful_gold_copy`) from Target A human rubric scoring (`human_judgements_prompt.md` `"up to -2"` deduction permits `3–4/5`).
- Harmonized Core Design Principle, Pillar 2B, Composite Verdict Rule, and `PROVER_TRIANGULATION_AND_GATES.json` (`95% CI < 0` on RPS vs. both comparators AND non-worsening `point ΔCE <= 0 and ΔTVD <= 0` vs. tier-aware constant, plus `|bias| <= 0.15` and `ICC(A,1) >= 0.85`).
- Closed all 5 Stage 3 validator bypasses in `validate_plan.py` (exact composite trigger/clause sets + uniqueness, Target B required safety subsets, stripped-Markdown parity checks across every Pillar threshold, explicit `**Status:** PLAN / PRE-REGISTRATION ONLY` check in both `README.md` and `PLAN.md`, and Stratum-1 partial-coverage rejection) with matching regression tests in `tests/test_plan.py`.
- Preserved `Exp 171`’s `46` confirmed vs. `5` provisional private-scope restriction, clarified Pillar 6 as operational acceptance (`judge_rate = mean(E_judge/5)` + `mean(P(5))`), removed `~50%` attribution from `Exp 30`’s `m = 23` crossing, aligned Pillar 6 solver/Harsh ordering, and labeled `0/28 -> 10.15%` as a hypothetical i.i.d. bound across `21` distinct tasks.

## Post-QA sync & renumber (`32 -> 33`, `0235691`)

- During pre-push `git fetch origin`, `origin/main` advanced (`10b4535..0235691`) with commits `d2dc60c`, `009a492`, and `0235691`, claiming `experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/`.
- Fast-forwarded onto `0235691`, renumbered this plan cleanly to `33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026`, incorporated `Exp 29` `candidate-fsc-v1`, `Exp 31` plotting-script CSV recovery, and `Exp 32` old-cohort bias falsification (`+0.186 [-0.096, +0.442]`), and re-verified all deterministic checks (`validate_plan.py`, `tests/test_plan.py`, `scripts/check_project.py`, AST `CC <= 10`, and `git diff --check`) without exceeding the 3-stage Mega QA model budget.
