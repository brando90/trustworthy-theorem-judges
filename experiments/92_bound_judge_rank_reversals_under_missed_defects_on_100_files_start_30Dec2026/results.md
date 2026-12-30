# Missed specification defects and judge rankings (12-30-2026)

**Doc link:** https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/92_bound_judge_rank_reversals_under_missed_defects_on_100_files_start_30Dec2026/results.md

**Status:** RUNNING (started 12-30-2026 15:33 CST)
**Last updated:** 12-30-2026 15:58 CST

| Phase | Status | Evidence |
|---|---|---|
| Design | DONE | [Pre-analysis plan](PREREG.md) on the opened 100-file panel |
| Sharp bounds | DONE | [All scenarios](bounds.json), one reversal and one tie in 89 single-miss scenarios |
| Within-task comparison | DONE | Two exact tests with Holm correction |
| Original Lean files | IN PROGRESS | Both controls passed. 53/100 attempted as of this checkpoint. Retain every timeout separately. |
| Paper and review | DRAFT | Conclusion on page 8, Appendix H on page 14. Review pending. |

## What changes when both screeners miss a defect?

The [plan](https://github.com/brando90/trustworthy-theorem-judges/commit/d01b45eb1dcb2f503dd05462f4bf67ee62e30d9d) was committed after Experiment 91 reported its findings and before these new computations. We verified all 300 source hashes and 200 successful screen records. The two screeners flagged 11 of 100 files, seven of which had adjudicated strict defects.

The three-judge average has greater area under the receiver operating characteristic curve (AUROC) than the human mean for ranking the seven detected defects, 0.8203 versus 0.7558. The paired difference of +0.0645 has a 95% task-bootstrap interval of [−0.0494, +0.2109] from Experiment 91 (9,971 valid draws of 10,000). That interval holds the detection labels fixed. Allowing one more positive among 89 unflagged files gives a sharp difference range of [−0.0170, +0.1230]. Item 098 would reverse the ranking and item 019 would tie it. These are counterfactuals. No file was relabeled.

| Within-task test | Files / tasks | Positive files | Informative tasks | Score vs null mean | Exact upper tail | Holm p |
|---|---:|---:|---:|---:|---:|---:|
| All files | 100 / 25 | 7 | 4 | 9 vs 6.5 | 120 / 2,304 | 0.1042 |
| Exclude tasks with missing main specifications | 88 / 22 | 3 | 1 | 2 vs 1.5 | 12 / 24 | 0.5000 |

The [Lean budget proof](RankBudget.lean) verifies the 34-file minimum conditional on the rank differences. Its [nine axiom checks](proof.json) and the [separate targeted contract proof](../93_check_gold_contract_on_the_single_rank_reversing_file_start_30Dec2026/results.md) passed. Two early automatic timeouts and two manual terminations after their 120-second deadline were retained. Serial replay continued at item005.

**TLDR-end:** [trustworthy-theorem-judges: Wave 3] The observed lead fails the one-miss robustness check. Neither conditional trend clears 0.05.
