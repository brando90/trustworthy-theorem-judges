# 12-03-2026 — Experiment 51 handoff

12-03-2026. Agent launched by ub9sc (ub9 = ultimate brando9 scalable coworker); orchestration lane vals-codex, skampere1 CPU only. Direct paid cost $0; no paid API calls, GPU, email, PR or branch. Semantic labels use Lean 4.22.0 proofs/evaluation and bounded Python replay; judge forecasts are model readings, no DT benchmark metric.

Astra high / Codex CLI, read-only and no tools: original M2 **INCONCLUSIVE**, M1 **FAILS** under the unchanged preregistered rule. M2 detects 186/188 labels and raises 0/100 gold-relative control alerts on the rewrites (the only M2 control alert is the TPM identity, 1/126); M1 raises 60/100 on the rewrites. These are reference-label results, limited by Python/Lean domain differences and an implicit replacement-interface convention. They do not establish a deployable trustworthy judge.

## What ran

- PREREG pushed `b0954381` at 09:52:23 PST. Bank frozen `c7d75292` before calls: 314 specifications, 25 tasks, 188 seeded labels, 126 controls. Never reconstruct, relabel or overwrite this bank after seeing scores.
- Original Astra: 1,884 request records, 1,883 valid JSON responses; one pre-call infrastructure failure. All 314 M2 medians and 313/314 M1 medians complete. Smoke responses are reused, not extra observations. Log: `logs/astra_full_12-03-2026.log`.
- Exploratory domain clarification: amendment `3ec306f9` pushed before its calls; 942 request records, 937 valid responses, three pre-call failures and two failed subprocess calls. 309/314 medians complete. Paired control alarms fall 74/124 to 39/124, but deletion detection falls 14/20 to 7/20. Paired Brier interval includes zero. This opened-task diagnostic does not replace original M1. Log: `logs/domain_diagnostic_12-03-2026.log`.
- All 2,820 successful Astra responses matched distinct native runtime transcripts: requested model, high effort, read-only sandbox, no tools. Actual Astra subprocess attempts total 2,822; all included-plan.
- Carbon high / agy CLI: two zero-token quota failures, including 12:05 recheck; reset remained over 106 hours away. Zero specification calls. Ensemble cannot be computed without all three models.
- Opus high / agy CLI: fixed two-task smoke ran 12:55–13:05:07 PST, two workers. 155 actual attempts produced 153 valid responses and two zero-token quota failures; then the job stopped. 13/35 M2 medians complete, all factorial; 0/35 M1 medians complete. Both full-bank verdicts INCONCLUSIVE. Observed M2 detection 7/8 and control alarms 0/5 on one task cannot establish population performance. Requested high model is reported by agy; thinking tokens are reported as zero. No tool steps observed; four successful streams have an unspecified warning event. Log: `logs/opus_after_reset_12-03-2026.log`.
- One Stanford Claude Code readiness probe, no spec judgment; no Vals Claude. All readiness calls are separate from scored observations.

## Verification and unfinished evidence

All 995 selected inputs, labels, semantic receipts and baseline features match the pre-call Git freeze. All 85 wrong-program certificates pass the post-hoc axiom audit: 1,821 proofs, only standard axioms. All 25 supplied Python test suites pass; separate source probes expose domain/abstraction mismatches. These checks do not repair semantic-interface ambiguity.

`reproduce_final.py` reruns the committed numerical scripts twice and records exact output hashes. `verify.py` checks frozen inputs, cache provenance, prompt binding and semantic receipts. Independent standard-library checks, oracle/tie/missingness/schema controls and a synthetic transport-budget test support the arithmetic. Reports and the LaTeX fragment are rendered from those outputs. Logs and receipts remain under `logs/` and `results/`.

Over-strong cases, domain-knowledge omissions and the natural-spec study are NOT_BUILT; helper defects cover only two task clusters. Natural candidates are inventoried (100 files), but zero validated replacement-program mappings exist here. This is below the required 40 labels; no human FSC metric or invented semantic label is supplied. Missing families prevent qualification. Retain the active folder path for review and unfinished evidence; no archive move.

## Independent QA should attack

1. Whether implementation definitions are fixed references or replaceable programs. Both equivalence-only deletion witnesses replace declarative and imperative functions; those two disagreements are not unambiguous semantic misses.
2. Whether the reference controls adequately capture Python intent. M1 alarms can identify source-domain omissions; M2 may anchor to an incomplete gold abstraction.
3. Remaining surface cues: gold edit similarity perfectly separates vacuous, weakened and dropped labels; weakening here is entirely vacuous, and subtle-false cases are concrete output offsets.
4. The TPM rewrite-invariance disagreement; missing-call denominators; low clustered qualification power; missing harder families.

QA update 12-07-2026: three read-only reviewers (claude-opus-5-5 Claude Code, grok-4.7 Grok CLI, gpt-6-astra Codex CLI, the judge's own family) all gave PASS-WITH-FIXES and reproduced every number; the fixes were applied here as wording and scope only. Vacuous, weakened and dropped are named-obligation edits (`dropped_0` deletes theorem declarations only; definitions and helpers stay as in gold). Perfect M2 counts sit beside the cues: the prompt names false, vacuous, weakened and dropped as output classes, an `axiom` line is in 25/25 cross_theorem items and no others, and gold edit similarity has AUROC 1.000. Many Astra replies report 0 reasoning tokens (568/942 M2), so high effort is a request only. Not checked: Lean certificates, 231-input Python replay, leave-one-task-out logistic, power simulation.

Suggested QA handoff (written 12-03-2026, before this QA): **gpt-6-astra, high effort, read-only Codex CLI**, or **claude-opus-5-5 high, read-only agy CLI**, inspecting committed evidence without changing labels. Comparison with the overlapping sibling is descriptive only; do not pool the shared-task studies as independent evidence.

12-03-2026 final execution state: all own judge jobs ended; no future judge launch remains. Carbon and full Opus coverage are unavailable within the bounded run. Final numerical rerun and publication receipts accompany results.md; direct spend remains $0.
