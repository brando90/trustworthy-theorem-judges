# Missed specification defects and judge rankings (12-30-2026)

**Doc link:** https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/92_bound_judge_rank_reversals_under_missed_defects_on_100_files_start_30Dec2026_end_30Dec2026/results.md

**TLDR:** A single missed defect could reverse the ordering of forecasts and human ratings. A [proof of coverage for that file](../93_check_gold_contract_on_the_single_rank_reversing_file_start_30Dec2026_end_30Dec2026/results.md) rules out one explanation for the reversal. [Dated notes](https://docs.google.com/document/d/1TgQybJdr1_5gZq0szhU2mi1xyD_rhWrx2plfNyoT2jc/edit?tab=t.vky9e2cigzmv).

[How much does the comparison depend on missed defects?](RESULTS_missed_defects.md)

**Status:** COMPLETE WITH 12 REPLAY TIMEOUTS (started 12-30-2026 15:33 CST)
**Last updated:** 12-30-2026 16:33 CST

| Phase | Status | Evidence |
|---|---|---|
| Design | DONE | [Pre-analysis plan](PREREG.md) on the opened 100-file panel |
| Sharp bounds | DONE | [All scenarios](bounds.json), one reversal and one tie in 89 single-miss scenarios |
| Within-task comparison | DONE | Two exact tests with Holm correction |
| Original Lean files | DONE | 100 attempted, 88 completed and 12 timed out. [Diagnostic receipt](replay.json) |
| Paper and review | DONE | Conclusion on page 8, Appendix H on page 14. See the review record below. |

## What changes when both screeners miss a defect?

The [plan](https://github.com/brando90/trustworthy-theorem-judges/commit/d01b45eb1dcb2f503dd05462f4bf67ee62e30d9d) was committed after Experiment 91 reported its findings and before these new computations. We verified all 300 source hashes and 200 successful screen records. The two screeners flagged 11 of 100 files, seven of which had adjudicated strict defects.

The three-judge average has greater area under the receiver operating characteristic curve (AUROC) than the human mean for ranking the seven detected defects, 0.8203 versus 0.7558. The paired difference of +0.0645 has a 95% task-bootstrap interval of [−0.0494, +0.2109] from Experiment 91 (9,971 valid draws of 10,000). That interval holds the detection labels fixed. Allowing one more positive among 89 unflagged files gives a sharp difference range of [−0.0170, +0.1230]. Item 098 would reverse the ranking and item 019 would tie it. These are counterfactuals. No file was relabeled.

### How far could the rankings move?

| Extra positives | Three-judge AUROC | Human AUROC | Paired difference |
|---:|---:|---:|---:|
| 0 | 0.8203 | 0.7558 | +0.0645 |
| 1 | 0.7174 to 0.8451 | 0.6977 to 0.7887 | −0.0170 to +0.1230 |
| 2 | 0.6374 to 0.8645 | 0.6520 to 0.8138 | −0.0665 to +0.1685 |
| 5 | 0.4773 to 0.9034 | 0.5582 to 0.8613 | −0.1463 to +0.2543 |
| 8 | 0.3812 to 0.9271 | 0.4988 to 0.8941 | −0.1827 to +0.3035 |

**H92a fails.** The same extra positive must apply to both rankings. Of 89 assignments, 87 preserve the sign, one ties it and one reverses it. For the reversal the two areas are 0.7432 and 0.7602. These are sharp ranges without a probability model. They differ from the Experiment 91 paired task bootstrap (Holm p = 0.7458). That study reports human minus forecast, so we reverse both the sign and interval order.

The first possible AUROC of at most 0.5 occurs at five misses for the forecasts and eight for the human mean. The counts and the single reversal survive restricting misses to one per task. If even the four rejected flags can hide a different defect, the lower bound at one miss falls to −0.0306 at item016. That file's flag concerned a default outside the precondition. See [all 90 primary, 26 distinct-task and 93 expanded scenarios](bounds.json), including zero misses and excluding the undefined all-positive case. The first adverse choices are in each mode's “first” field.

Deleting one task at a time, the observed difference stays positive in 25/25 cases (+0.0088 to +0.1110). In all 25, the lower endpoint for one miss is negative (−0.0880 to −0.0028). The corresponding upper endpoints are +0.0935 to +0.1778. These comparisons reuse files. A stable sign under deletion does not protect against missed labels.

### Does the rating trend hold within tasks?

| Within-task test | Files / tasks | Positive files | Informative tasks | Score vs null mean | Exact upper tail | Holm p |
|---|---:|---:|---:|---:|---:|---:|
| All files | 100 / 25 | 7 | 4 | 9 vs 6.5 | 120 / 2,304 | 0.1042 |
| Exclude tasks with missing main specifications | 88 / 22 | 3 | 1 | 2 vs 1.5 | 12 / 24 | 0.5000 |

**Neither H92b nor H92c passes at 0.05.** Relative to the task-conditioned mean, the excess risk scores per positive are 0.357 and 0.167 bands. The exact raw tails are 0.05208 and 0.5000. We used Holm for these two comparisons. The original pooled analysis used a different family of four tests (Holm p = 0.0367). The conditional results provide little precision about the existence or size of a within-task trend.

We used 0 for unanimous five, 1 for other means at least four and 2 for lower means. The reference model permutes detected labels within the four files of each task, fixing each task's positive count. Summing over all placements gives the tails above. Solver differences and shared raters can undermine exchangeability. Removing tasks 01, 17 and 18 also removes a fourth positive on a task with a missing main specification. Only prime Fibonacci still has a variable score.

### How much review could resolve the sign?

With P positives, a file contributes its doubled midrank difference (forecast risk minus human risk) to a numerator over 2P(100−P). The observed numerator is 84. Item098 contributes −109 and item019 contributes −84. With any number of misses, every remaining negative contribution could enter. Clearing the most negative differences first maximizes the lower bound, because exchanging a selected entry for a more negative one cannot worsen it.

| Perfect negative audits | What would follow |
|---|---|
| Best 33 targeted | A numerator of −9 would remain possible. |
| Best 34 targeted | Minimum +4. The [ordered list](bounds.json) is under “audit”, field “ids”. |
| 84 uniform without replacement | Probability of missing the sole extra positive is 5/89, above 5%. |
| 85 uniform without replacement | Probability is 4/89, below 5%. With more positives the probability of missing all is smaller. |

The [Lean proof](RankBudget.lean) verifies the 34-file minimum conditional on the rank vector. All [nine axiom checks](proof.json) pass. The targeted goal is a positive difference for any number of remaining misses. The random goal is exclusion of even one hidden positive at a one-sided 5% level following zero discoveries. Neither set of audits took place. The narrower [string proof](../93_check_gold_contract_on_the_single_rank_reversing_file_start_30Dec2026_end_30Dec2026/results.md) does not count as a definitive clearance.

### Original-file diagnostic

We replayed the 100 unmodified sources with Lean 4.22.0 and the pinned Mathlib. Each process used one Lean thread. Two workers began in item order. Items 001 and 002 timed out automatically. Items 003 and 004 were manually stopped after the 120-second deadline when the parent process stalled. We resumed serially at 005. Timeouts were never retried or counted as clean. The controls correctly accepted 2 + 2 = 4 and rejected 2 + 2 = 5.

| Panel | Attempted | No errors | Errors | Timeout | Warnings on completed files |
|---|---:|---:|---:|---:|---|
| All files | 100 | 77 | 11 | 12 | 126 on 21 files |
| Unflagged | 89 | 71 | 7 | 11 | 74 on 14 files |
| Union of flags | 11 | 6 | 4 | 1 | 52 on 7 files |
| Of which, confirmed | 7 | 3 | 4 | 0 | 40 on 6 files |

The [diagnostics](replay.json) show one direct false evaluation. Line 722 of item034 asserts an invalid Base32 concatenation law over a finite list. We inspected the original proposition and matched the error to the known Experiment 90 case. It was already counted. The other compiler errors did not directly refute a closed proposition by decision. **Correction to the earlier report.** Of the six defects previously called “silent”, three original files returned without errors (011, 069, 080) and three returned separate errors (031, 065, 094). Item031 had 39 errors and item065 had six. On the top-rated Fibonacci file (094), the simplifier made no progress at line 296. Experiment 89 repaired the proof on a copy at lines 294–296, preserving the definitions. The domain failure remains valid. The earlier description that the original file compiled was incorrect. A failed proof or a possible arithmetic counterexample in a tactic message is insufficient to label a specification false.

**We verified no additional false statements among the 89 unflagged files.** Only 78/89 finished within the deadline. This channel detects particular false assertions. It cannot exclude missing postconditions, interpret timeouts or certify completeness. Timeout IDs were 001, 002, 003, 004, 017, 050, 052, 054, 056, 060, 063, 093. The primary analysis remains unchanged.

### Methods and scope

We reused the two high-effort full-file screens (Opus 5.5 and GPT-6 Astra), human means and stored three-judge forecast means. Lower means give higher defect risk. [Code](analysis92.py) computes exact fractions and [tests](test_exp92.py) compare to independent pair counting and direct enumeration. A second implementation enumerates the allowed subsets within each task, then combines the extreme sums by dynamic programming. It matches all 1,254 endpoints across 209 scenarios, three objectives and both directions. No fitting, rescoring of human judgments, hidden data, new scientific model calls or new predictive-loss contrasts were involved. The 11 adjudications are assumptions in the main analysis. Verification was selective and unblinded, so seven is a lower bound. New paid API spend was $0.00.

[Pre-analysis plan and ICML form response](PREREG.md) · [Numerical receipt commit](https://github.com/brando90/trustworthy-theorem-judges/commit/8f784d89) · [Lean checks](https://github.com/brando90/trustworthy-theorem-judges/commit/6b92b897) · [Isolated reproduction package](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/appendix_h.zip)

## Verification · 12-30-2026

[Completed analysis and replay](https://github.com/brando90/trustworthy-theorem-judges/commit/39df11d07972317f2a6dcaba43ed83ed84604c21) · [Review and corrections](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/qa/qa_12-30-2026_grok.md). The Stanford client hit its quota before review. Grok 4.7 High completed the requested Light QA (1 model, 1 stage). We narrowed the abstract, added the possible tie and the exchangeability caveat, and matched the area estimates to four decimals. The numerical, proof, test and PDF checks passed.

**TLDR-end:** [trustworthy-theorem-judges: Wave 3] The observed lead fails the one-miss robustness check. Neither conditional trend clears 0.05.
