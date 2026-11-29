# Mega QA Stage 1: Codex GPT-6 Astra (ultra)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/qa_mega_11-29-2026/stage1_codex_astra_ultra.md>

**TLDR:** Stage 1 read-only Mega QA audit by Codex CLI (`gpt-6-astra`, `model_reasoning_effort = "ultra"`) against base `10b4535c0ecae90c0189dcbebda25e614028307b` returned **FAIL** (`0` Critical, `12` Major, `4` Minor, `STRUCTURAL: NEEDS_WORK`), identifying rubric-vs-entailment target mismatches, unverified power figures, JSON–Markdown parity gaps, and validator/privacy loopholes—all reconciled after Stage 1.

**Date:** 11-29-2026
**Harness / Model / Effort:** `codex exec --dangerously-bypass-approvals-and-sandbox` / `gpt-6-astra` / `ultra`
**Base commit:** `10b4535c0ecae90c0189dcbebda25e614028307b`
**Tokens used:** `152,339`

## Findings reported by Stage 1

### Verdict

```text
VERDICT: FAIL
CRITICAL_ISSUES: 0
MAJOR_ISSUES: 12
MINOR_ISSUES: 4
STRUCTURAL: NEEDS_WORK
SUMMARY: The plan requires corrections to target-dependent gates, source attribution, prospective study prerequisites, and JSON–Markdown parity before acceptance. Existing deterministic checks pass but do not enforce the claimed safeguards; this read-only Stage 1 audit changed no repository files.
```

### Major findings (12)

1. **Human ratings are incorrectly treated as binary entailment decisions.** `PLAN.md:45` called a human-target score `>= 4` a false pass whenever a countermodel exists, while `human_judgements_prompt.md:27` allows score `4` with 1–2 minor missing guarantees. Likewise, `PLAN.md:129` required every gaming condition to score `<= 1`, although fully covering theorem spam may score `3` after the maximum two-point penalty.
2. **Imported certificates do not uniformly satisfy the proposed Target B checks.** `Exp 175`’s earlier `708` rows used conditions `1–4` (`counted_all5` shifts `8/708` labels), and `IndustrySet`’s six gates verify `#check_bridge_sound` (body non-unfolding) rather than candidate-free reproving rejection; require a compatibility audit before treating these labels as new Target B truth.
3. **Target C’s natural bounded-search outcomes are missing.** `Exp 171` has `51` natural truth certificates and `0/100` observed natural search outcomes (`400k` heartbeats / `45s`), while `Exp 175` uses a different multi-stage synthesis procedure.
4. **The entailment denominator is wrong.** `PLAN.md:46` misdescribed `883/1,024` as entailed versus refuted/dropped items; `883/1,024` is agreement between Lean acceptance and the two-judge FSC score, whereas total Lean-accepted runs in `Exp 175` are `831/1,024`.
5. **The 513-probe description mixes verification statuses and populations.** `correlation-is-not-trust` Exp 10’s `probes_manifest_public.json` contains `399` passing, `84` failing, and `30` unset `lean_ok` values, distinct from the `45` held-out criterion artifacts (`42` original `lean_ok = False`).
6. **The anchoring intervention is misidentified.** `README.md:16` attributed `+0.639–+0.697` (`p_Holm = 0.0006`) on `PeerTwin-15` to canonical-gold vs. peer-reference substitution; those values measure `Self - Peer5`, while `Gold - Peer5` differences from displayed means are `+0.369`, `+0.391`, and `+0.576`.
7. **Several power/statistical claims lack supporting receipts.** `46–51` tasks, `84–94%` empirical power, `30–35%` power, `>= 105` tasks, and `p = 0.241` had no matching committed calculations; `Exp 30` only establishes an interval-width extrapolation crossing `0` at `23` tasks (`-0.0351`).
8. **The prospective split/data-use amendment is missing.** `PRIORITY_2_VS_4_11-09-2026.md` requires disjoint task-family (`T`), solver-configuration (`A`), and rater-identity (`H`) pools and a formal amendment governing reuse of inherited ratings before Wave-2 fitting or sealed testing.
9. **The composite decision rule is statistically insufficient and incomplete.** Accepting self-preference on CI overlapping `0` does not establish `[-0.20, +0.20]` equivalence; `0/28` countermodels gives a `10.15%` one-sided exact 95% upper bound (`> 5%`), requiring `n >= 60` (`0/60` gives `< 5%`); intermediate/overlapping verdict bands needed exact mutual exclusivity.
10. **JSON and Markdown acceptance rules differ.** `PROVER_TRIANGULATION_AND_GATES.json` omitted prior-baseline comparison, repeat/order/verbosity bounds, TOST self-preference interval requirements, selective false-pass reduction, conditional hybrid applicability, `10,000` bootstrap draws in Markdown, and composite verdict logic.
11. **The validator does not enforce scientific integrity or parity.** `validate_plan.py` passed temporary mutations deleting threshold blocks, loosening false-pass tolerance to `0.90`, marking timeouts as negative truth, disabling small-model approval, and adding measured verdict claims.
12. **Document/privacy coverage has holes.** Header scanning skipped nested `*.md` files; privacy scanning skipped `qa_mega_*` paths; `tests/test_plan.py:51` split an actual rater name across string literals instead of testing with synthetic mocked roster data.

### Minor findings (4)

1. `README.md:15` cited OCR Kendall `tau = 0.566`, whereas Figure 7 on page 4 of `autumn_Research_2025-2.pdf` prints `0.595`.
2. `README.md:32` and `PLAN.md:111` truncated `Exp 175` `Harsh int_ref (DT)` bounds to `0–2/256`; `Claude Fable 5.1` spans `1–6/256` (full across-agent range `0–6/256`).
3. `PROVER_TRIANGULATION_AND_GATES.json` used a non-existent Exp 171 folder slug, lowercase `results.md` for `correlation-is-not-trust` Exp 10 (`RESULTS.md`), and linked an unwritten `qa_mega_11-29-2026/` synthesis file.
4. `check_manifest` had cyclomatic complexity `13` (`> 10`), though function length was `<= 30` lines.

## Resolution log

All `12` Major and `4` Minor findings were reconciled in `PROVER_TRIANGULATION_AND_GATES.json`, `README.md`, `PLAN.md`, `scripts/validate_plan.py`, `tests/test_plan.py`, and this `qa_mega_11-29-2026/` folder prior to Stage 2.
