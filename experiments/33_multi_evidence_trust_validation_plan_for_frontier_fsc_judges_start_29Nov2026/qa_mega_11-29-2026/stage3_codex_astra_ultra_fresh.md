# Mega QA Stage 3: Fresh-Context Codex GPT-6 Astra (ultra)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mega_11-29-2026/stage3_codex_astra_ultra_fresh.md>

**TLDR:** Stage 3 clean-eyes acceptance review. Attempt 1 (`claude -p --model claude-fable-5-1 --effort max`) failed authentication across all local Claude Code profiles (`loggedIn: false`; no API key fallback per Hard Rule 3), so Attempt 2 ran via the canonical strongest-model fresh-context substitute (`codex exec -m gpt-6-astra -c 'model_reasoning_effort="ultra"'`) and returned **FAIL** (`0` Critical, `5` Major, `4` Minor, `STRUCTURAL: PASS`) before final reconciliation of all 5 Major and 4 Minor items below.

**Date:** 11-29-2026
**Attempt 1 (unavailable):** `claude -p --dangerously-skip-permissions --model claude-fable-5-1 --effort max` (`loggedIn: false` across `~/.claude`, `~/.claude-vals`, `~/.claude-su`; no API key fallback)
**Attempt 2 (canonical substitute):** `codex exec --dangerously-bypass-approvals-and-sandbox -m gpt-6-astra -c 'model_reasoning_effort="ultra"'` (fresh context; read-only)
**Base commit:** `10b4535c0ecae90c0189dcbebda25e614028307b`
**Tokens used (Attempt 2):** `109,206`
**Missing diversity note:** Third-company Anthropic Stage 3 diversity could not be executed locally because all three Claude Code CLI subscriptions had expired OAuth logins at run time.

## Findings reported by Stage 3 (Attempt 2)

### Verdict

```text
VERDICT: FAIL
CRITICAL_ISSUES: 0
MAJOR_ISSUES: 5
MINOR_ISSUES: 4
STRUCTURAL: PASS
SUMMARY: Most earlier corrections are present and all requested deterministic checks pass, but scientific gate contradictions, missing source restrictions, and reproducible validator bypasses prevent acceptance. This read-only review changed no repository files.
```

### Major findings (5)

1. **`theorem_spam` gate vs. human rubric:** `PLAN.md:81` labeled `<= 3/5` rubric-faithful, whereas `human_judgements_prompt.md:36–40` deducts **up to** 2 points (`4/5` remains permissible under Target A). Resolved by distinguishing Target A human-rubric agreement from Pillar 3 Stratum 2’s stricter operational anti-gaming gate (`<= 3.0/5` and `>= 1.0` drop below `faithful_gold_copy`).
2. **Acceptance metrics mismatch (`PLAN.md:13` vs. `PROVER_TRIANGULATION_AND_GATES.json`):** `PLAN.md:13` mentioned beating comparators on RPS, CE, and TVD, while detailed gates checked RPS + `|bias|` + `ICC(A,1)`. Resolved by harmonizing Core Principle, Pillar 2B, Composite Verdict Rule, and JSON (`95% CI < 0` on RPS vs. both comparators AND non-worsening `point ΔCE <= 0` and `point ΔTVD <= 0` vs. tier-aware constant, plus `|bias| <= 0.15` and `ICC(A,1) >= 0.85`).
3. **Validator in-memory mutation bypasses:** Stage 3 proved `validate_plan.py` still accepted replacing composite clauses with duplicate dummy strings, clearing `required_checks`/`forbidden`, changing JSON `max_confident_full_coverage_score5_false_pass_on_lean_countermodels` to `0.01`, marking `README.md` `EXECUTED`, and moving partial-coverage attacks back into Stratum 1. Resolved by enforcing exact verdict clause sets/uniqueness, Target B required safety sets, stripped-Markdown parity checks on every Pillar threshold, explicit `**Status:** PLAN / PRE-REGISTRATION ONLY` checks in both `README.md` and `PLAN.md`, and regex Stratum-1 boundary validation—all backed by new unit tests in `tests/test_plan.py`.
4. **`Exp 171` `51`-pair scope restriction:** `veribench@389c296d57:experiments/171_.../RESULTS_natural_truth_v8_adapters.md` marks `5` of `51` `T1` pairs as resting on a provisional private-theorem scope not yet confirmed by Brando (`46` confirmed / `5` provisional). Resolved across `README.md`, `PLAN.md`, and `PROVER_TRIANGULATION_AND_GATES.json` (`exp171_provisional_5_pairs_excluded_unless_confirmed: true`).
5. **Pillar 6 operational vs. three-valued semantics & `judge_rate`:** Clarified Pillar 6 as an operational acceptance & scoreboard comparison against `Exp 175`’s `1,024` runs (retaining only `28` refuted countermodels as semantic refutations out of `193` non-accepted rows) and defined `judge_rate = mean(E_judge[0..5] / 5.0)` primary + `mean(P_judge(score = 5))` secondary.

### Minor findings (4)

1. Removed `"~50% power at 23 tasks"` attribution from `Exp 30` (`m = 23` is strictly where `Exp 30`’s interval-width extrapolation crosses `0` at `-0.0351`).
2. Reordered Pillar 6 `Exp 175` solvers and `Harsh int_ref (DT)` ranges into matching descending order (`Claude Fable 5.1` `220/256`, `1–6/256`; `GPT-6 Astra` `209/256`, `0–2/256`; `GPT-5.6 Sol` `205/256`, `0–1/256`; `Claude Opus 5` `197/256`, `0–2/256`).
3. Annotated `0/28 -> 10.15%` explicitly as a **hypothetical i.i.d. `n = 28` bound** (`Exp 175`’s `28` countermodel rows span **`21` distinct tasks**).
4. Cleaned pre-existing `__pycache__` bytecode before landing so literal all-file scans contain zero synthetic test email patterns alongside zero real emails or rater names.

## Resolution status

All `5` Major and `4` Minor findings from Stage 3 were fixed and verified by `validate_plan.py`, expanded `tests/test_plan.py`, `scripts/check_project.py`, AST complexity verification (`CC <= 10`, `< 50` lines), and `git diff --check`.
