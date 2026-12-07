# 12-07-2026 — Independent results QA of Exp 51 (Claude Opus 5.5)

Reviewer: Claude Code, claude-opus-5-5 (Opus 5.5), Stanford account. Read-only, no edits, no model or network calls by the reviewer. Prompt: [results_qa_exp51_prompt.md](results_qa_exp51_prompt.md). Repo state reviewed: main at 79ba40bc. Final answer only, verbatim below (run by ub9sc, AT-3890, on skampere1).

Claude Code, claude-opus-5-5 (Opus 5.5), read-only reviewer

VERDICT: PASS-WITH-FIXES

**Honest headline:** On 314 frozen, deterministically seeded specs over 25 tasks, gpt-6-astra (high effort, Codex CLI, no tools; median of 3 repeats, flagged at p ≥ 0.5) scored as follows:
- **With gold (M2):** detects 186/188 seeded labels and raises 1/126 control alerts measured against gold (0/100 rewrites). Brier 0.009 vs 0.240 and cross-entropy 0.071 vs 0.674 against a constant base rate. Verdict **INCONCLUSIVE**, because over_strong and domain_missing were not built and buggy_helper has only 2 clusters.
- **Reference-free (M1):** detects 181/187 and raises 76/126 gold-relative control alerts (60/100 rewrites). Dropped-property AUROC is 0.572 [0.464, 0.680], and cross-entropy is worse than the constant (1.711 vs 0.674). Verdict **FAILS**.
- **Easy constructions:** "dropped" deletes every asserted theorem; "weakened" is a tautology, which makes it vacuous; and an `axiom` line appears only in the contradiction (cross-theorem) items. Gold edit similarity alone separates vacuous, weakened and dropped with AUROC 1.0.
- **Other models:** claude-opus-5-5-high (agy CLI) completed 13/314 M2 and 0/314 M1, and gemini-4-carbon-high (agy CLI) completed 0/314, both because of quota. Both are INCONCLUSIVE, with no measured performance.
- **Scope:** This does not show a trustworthy spec judge.

**MUST-FIX**
1. In `results.md:20-31`, the family table and the M2 table at `:49-57` present "dropped" with no definition. Add beside them: "dropped = every asserted theorem deleted; Prop helper definitions (e.g. q013–q021) and executable definitions kept; not a single-obligation omission (18 dropped_0 complete deletions, 2 dropped_1 leaving one equivalence theorem)." Source: `diff bank/task_10_lower_median/identity.lean dropped_0.lean` and the bank condition counts.
2. The perfect M2 counts at `results.md:5` and `:35` need their construction and prompt cues next to them. The prompt's required output vocabulary names "false, vacuous, weakened, dropped" (PREREG:31). `^axiom` appears in 25/25 cross_theorem files and in 0 files of any other family. That point needs saying plainly; "deliberately conspicuous" at `:260` does not say it.
3. In `results.md:80-89`, rename the "False alarms" column to "Gold-relative control alerts". `HANDOFF.md:5` ("flags 60/100 rewrites") should say the same, since `:260` admits these are not independently established errors.

**SHOULD-FIX**
1. `results.md:244/248` claim Codex high effort but leave out that many successful Astra responses report `reasoning_output_tokens=0`: 568/942 in M2, 358/941 in M1 and 364/937 in the domain diagnostic. Source: the `attempts[].usage` field in `results/cache/gpt-6-astra/*.json`. Add the same caveat already given for agy.
2. Near `results.md:234`, state that length alone does not rank the defects. spec_length gives weakened AUROC 0.281 and dropped 0.579, while gold similarity (1.000) and theorems-per-function (dropped 0.911) do. In the raw features, gold similarity is 0.986–1.000 for controls and 0.443–0.932 for vacuous, weakened and dropped.
3. In `results.md:5`, change "TPM identity is flagged" to name the item, `task_24_trusted_platform_module_hash_safe__identity`, and call it "the only M2 control alert (1/126)".
4. In the M2 tables, put the coverage limits beside the 1.000 rows: subtle_false has 13 clusters (concrete output offsets only), buggy_helper has 2 clusters, and 314 specs were built against the 450 target.

**REPRODUCED:** I recomputed these from the raw cache by re-parsing `attempts[-1].text`; 0 parsed-value mismatches, and 400/400 prompt SHA-256 hashes matched. All of the following matched `results.md` and `analysis.json` exactly:
- **Aggregation:** median of the 3 repeats, flagged at p ≥ 0.5. Missing forecasts count as misses or false alarms, and as 0.5 in proper scores and AUROC.
- **M2 detection:** 186/188 overall. By family: false 50/50, subtle_false 26/26, vacuous 34/34, weakened 31/31, dropped 18/20, buggy_helper 2/2, cross_theorem 25/25.
- **M2 misses and alerts:** the two misses are both `dropped_1` (factorial, digit sum). Control alerts: identity 1/25, rewrites 0/100, equivalent 0/1.
- **M1 detection:** 181/187 observed. subtle_false is 25/26 including the missing item, and dropped is 14/20.
- **M1 control alerts:** 76/126 (15/25, 60/100, 1/1).
- **AUROC:** dropped 0.9937 (M2) and 0.5716 (M1); M2 false-family AUROC 0.996; M1 0.909.
- **Proper scores:** base rate 0.599. Brier 0.0093 / 0.2403 (M2) and 0.2498 (M1). Cross-entropy 0.0710 / 0.6735 (M2) and 1.7111 (M1).
- **Coverage:** Opus 13 complete M2 items (7/8 detected, 0/5 alerts) and 0 M1; Carbon 0.
- **Task-clustered intervals:** I rebuilt them with seed 20261203 and 10,000 draws, plus the Wilson envelope:
  - M2 dropped detection [0.6855, 1.0]
  - M1 dropped detection [0.4694, 0.8889]
  - M1 rewrite alerts [0.4074, 0.78]
  - M1 dropped AUROC [0.4643, 0.6802]
  - M2 dropped AUROC [0.9817, 1.0]
  - M2 cross-entropy difference [−0.675, −0.502]
  - M1 cross-entropy difference [0.361, 1.843]
- **Domain diagnostic:** 309 complete and 308 pairs; paired control alerts 74/124 fall to 39/124; dropped detection 14/20 falls to 7/20; observed detection 172/185.
- **Verdict logic:** M2 INCONCLUSIVE and M1 FAILS (3 clauses) follow literally from PREREG:39 plus AMENDMENT_01 item 6.
- **Wording:** "trustworthy" appears only in negations, and "certificate" refers only to Lean wrong-program proofs. There is no "calibrated" and no correlation headline. RPS and TVD do not apply because the target is binary. Model and harness are named everywhere.
- **Nothing failed to match.**

**NOT CHECKED:**
- Lean certificates and the 1,821-proof axiom audit: no Lean rerun.
- The Python source audit replay, including the mean-absolute-deviation empty-input case.
- Prompt hashes for the remaining ~2,580 records (I checked 400).
- Opus and agy stream transcripts, and the native Codex transcript matching.
- Baseline leave-one-task-out fits: I checked only the raw gold-similarity ranges.
- The power simulation.
- The rewrite-invariance ledger beyond the one M2 alert.
- Whether the M1 domain-type alert reasons are as described: I did not read the reason texts.
- The mega report and `.tex` fragment.

**TLDR-end:** [ttj: Exp 51 QA] Every Exp 51 headline number reproduces from the raw cache, and the M2 INCONCLUSIVE / M1 FAILS verdicts follow the preregistered rule. Before the perfect M2 counts can stand as a headline, `results.md` still needs the dropped definition (every theorem deleted), the prompt-vocabulary and `axiom` cues, the gold-relative relabeling of control alerts, and the zero-reasoning-token disclosure.
