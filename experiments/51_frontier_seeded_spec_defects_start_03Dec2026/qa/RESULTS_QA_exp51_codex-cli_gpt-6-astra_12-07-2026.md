# 12-07-2026 — Independent results QA of Exp 51 (GPT-6 Astra)

Reviewer: Codex CLI, gpt-6-astra, xhigh reasoning, Vals Codex login, no bwrap sandbox (a first attempt with sandbox read-only was blocked by bwrap loopback and produced no review). Same model family as the judge, so the least independent of the three. Read-only, no edits, no model or network calls by the reviewer. Prompt: [results_qa_exp51_prompt.md](results_qa_exp51_prompt.md). Repo state reviewed: main at 79ba40bc. Final answer only, verbatim below (run by ub9sc, AT-3890, on skampere1).

Harness: Codex; model: GPT-6 (exact reviewer variant not exposed).

VERDICT: PASS-WITH-FIXES

GPT-6 Astra / Codex CLI, high effort, shows strong gold-relative agreement on this synthetic, cue-rich bank with gold supplied, but M2 remains **INCONCLUSIVE**. Reference-free M1 **FAILS the frozen rule**, which does not establish that every control alert is a semantic mistake. Claude Opus 5.5 high / agy CLI has only 13 completed M2 forecasts on one task, insufficient for general conclusions; Gemini 4 Carbon high / agy CLI has none. These are model readings, with Lean/Python used for label evidence only, no differential-testing benchmark metric, and no established trustworthy judge.

Paths below are relative to `experiments/51_frontier_seeded_spec_defects_start_03Dec2026/`.

MUST-FIX / SHOULD-FIX:

1. **SHOULD-FIX — control terminology.** At `results.md:80` and `results.md:123`, replace “correct control / False alarms” with “reference-labeled control / Gold-relative control alerts.” Sources: `results.md:214` and `results.md:260`; raw replies confirm the trusted-platform-module identity probabilities 0.99/1/1 versus four rewrite medians of 0.01, while local Python replay confirms the empty-list `ZeroDivisionError`.

2. **SHOULD-FIX — obligation scope beside counts.** At `results.md:35` and `results.md:49`, explicitly say “theorem-obligation deletion or tautologization under a replaceable-implementation convention; executable definitions and proposition helpers remain.” Sources: `AMENDMENT_01_12-03-2026.md:6`, `bank/task_05_factorial/dropped_0.lean:5`, and `results/deep_validation/task_05_factorial/dropped_1.lean:5`; existing caveats correctly explain this, and I found no “complete deletion” wording in the reviewed reports.

3. **SHOULD-FIX — prompt and construction cues beside perfect counts.** Add beside `results.md:51`: “The output vocabulary names false/vacuous/weakened/dropped; visible axioms identify every contradiction construction, and gold edit distance perfectly ranks vacuous/weakened/dropped against controls.” Source: `scripts/run_judges.py:6` and direct bank/feature recomputation: axioms occur in 25/25 contradiction candidates and 0/126 controls; edit-distance area under the ROC curve (AUROC) is 1.000 for those three families. The prompt does **not** explicitly name “contradictory” or disclose item labels.

REPRODUCED:

- Parsed 2,973 successful raw reply texts independently: zero disagreements with cached parsed objects. Reconstructed all 2,981 prompts exactly; prompt/cache hashes matched.
- Three-repeat **median**, requiring all three successful replies; alert threshold **p ≥ 0.5**. Missing forecasts count as detection misses/control alerts, with 0.5 imputation for missing-inclusive probability scores.
- **M2:** detection **186/188**; false **50/50**, subtle_false **26/26**, vacuous **34/34**, weakened **31/31**, dropped **18/20**, buggy_helper **2/2**, cross_theorem **25/25**. Control alerts **1/126**; rewrites **0/100**.
- **M1:** observed detection **181/187**, or **181/188** including missingness; dropped **14/20**; control alerts **76/126**, rewrites **60/100**. Dropped AUROC: M2 **0.993651**, M1 **0.571627**.
- Brier: M2 **0.009324**, M1 **0.249754**, constant **0.240253**. Cross-entropy: M2 **0.071010**, M1 **1.711135**, constant **0.673525**.
- Completed forecasts: Opus **13/314 M2**, **0/314 M1**, observed detection **7/8**, controls **0/5**; Carbon **0/314** in both modes.
- Task-clustered 95% intervals matched, including M2 dropped detection **[0.685501, 1]**, M2 rewrite alerts **[0, 0.133192]**, M1 dropped AUROC **[0.464286, 0.680184]**, and M1 cross-entropy difference **[0.360937, 1.842559]**. All 78 aggregate comparisons matched within \(10^{-12}\); no numerical discrepancies found.

The verdicts follow literally from the preregistration and amendments. Scope is disclosed correctly: **314/450** specifications; subtle_false **26/13 clusters**, buggy_helper **2/2**; over_strong, domain_missing, and natural-spec evaluation unbuilt. No unqualified certification/calibration claim was found. Human ranked probability score, cross-entropy, and total variation distance remain unavailable; no correlation headline substitutes for them.

NOT CHECKED: Fresh Lean compilation, exhaustive semantic adjudication, diagnostic-condition metrics, or external execution/billing provenance. This was local, read-only review without model/network calls. No experiment README exists; repository and experiment-index READMEs were checked.
