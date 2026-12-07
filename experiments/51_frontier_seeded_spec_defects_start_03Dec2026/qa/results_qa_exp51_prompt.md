You are an independent, read-only results reviewer (mega QA) for the git repo in your working directory (brando90/trustworthy-theorem-judges, fresh clone of main). Do not edit, commit or push anything, do not make model or network calls, do not print secrets. You may run read-only local commands (cat, grep, python3 for reading JSON/recomputing). Write nothing except your final answer (stdout). Name yourself on the first line: harness and model.

Project goal (README): the trustworthy judge is a FORMAL-SPEC judge, NOT a Lean replacement. Lean checks code against the spec; nothing checks the spec. Lean/Python replay may ONLY label ground truth for seeded spec defects. Question: do frontier judges catch wrong or incomplete formal specs (false, contradictory, vacuous, weakened, dropped property) without false alarms on correct restatements?

Review the executed, frozen Exp 51: experiments/51_frontier_seeded_spec_defects_start_03Dec2026/ (PREREG.md, AMENDMENT_01..03, results.md, HANDOFF.md, PLAN_QA_COMPLIANCE.md, results/analysis.json, results/bank.json, results/cache/<model>/<sha>.json + .prompt.txt = RAW judge replies and the exact prompts, scripts/analyze.py). Judge: gpt-6-astra via Codex CLI, high effort, 3 repeats, modes M2 (with gold spec) and M1 (reference-free).

Do (in order):
1. RECOMPUTE from the raw cache (not from analysis.json) and compare to results.md: M2 detection 186/188 and per-family counts; M2 control alerts 1/126 and rewrites 0/100; M1 detection 181/187 (dropped 14/20); M1 control alerts 76/126 and rewrite alerts 60/100; how the 3 repeats are aggregated (median?) and the 0.5 threshold; dropped AUROC (M1 0.57, M2 0.994); Brier 0.009 vs 0.240 (M1 0.250), cross-entropy 0.071 vs 0.674 (M1 1.711); the Opus 13/314 and Carbon 0/314 counts. Spot-check at least 3 task-clustered intervals against analysis.json/analyze.py.
2. LABELS and SCOPE (attack these specifically, as Exps 90/91 QA found): (a) are "dropped"/"vacuous"/"weakened" labels named-obligation deletions (retained executable definitions or proposition helpers mean it is not a whole-contract defect; "complete deletion" wording)? (b) are control alerts "gold-relative control alerts" rather than native false alarms (Python vs Lean domain differences, e.g. empty input; the TPM identity flagged while 4 rewrites are not)? (c) are construction and prompt cues stated beside the perfect M2 counts (prompt names false/contradictory/vacuous defects; an `axiom` line, gold edit similarity, or length alone ranks defects)? (d) coverage claims: over_strong, domain_missing and natural model-written specs are NOT built; 450-spec target not reached; subtle_false/buggy_helper cluster counts.
3. OVERCLAIMS: any "trustworthy", "certified", "validated", "calibrated" (only with a reliability diagnostic, else "fitted"), "proves" language in results.md/HANDOFF/README for Exp 51; does the verdict (INCONCLUSIVE / FAILS) follow literally from the PREREG + AMENDMENT decision rule? Order: RPS, CE, TVD before any correlation; model AND harness named.
4. State what the honest per-model headline should say.

OUTPUT (stdout, max 700 words):
Line 1: harness and model.
VERDICT: PASS | PASS-WITH-FIXES | FAIL
Honest one-paragraph headline.
MUST-FIX / SHOULD-FIX: numbered, each at most 3 sentences with file:line and the correct text or number and its source.
REPRODUCED: numbers you recomputed from raw files and matched, and any that did NOT match (with both values).
NOT CHECKED: what you could not check and why.
