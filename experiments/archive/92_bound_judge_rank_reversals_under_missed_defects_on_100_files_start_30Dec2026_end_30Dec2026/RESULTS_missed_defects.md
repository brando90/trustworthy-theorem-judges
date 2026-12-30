# How much does the comparison depend on missed defects? · 12-30-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/92_bound_judge_rank_reversals_under_missed_defects_on_100_files_start_30Dec2026_end_30Dec2026/RESULTS_missed_defects.md>

**TLDR:** One hypothetical label change is enough to reverse the observed ordering. Whether that file really contains a defect is a separate question. The new proof rules out one mechanism.

Lower mean coverage ratings signal greater risk. On 100 unedited Lean files from 25 tasks, the three-judge forecast ranks seven detected strict defects above the other files more often than human mean ratings do. The difference in area under the receiver operating characteristic curve is +0.0645. The earlier paired 95% task-bootstrap interval of −0.0494 to +0.2109 already includes zero. This study asks what happens when the labels themselves change.

| Reviewer question | Answer on this panel | Limit |
|---|---|---|
| Does the sign survive a missed defect? | No. With the 11 original decisions fixed, 87 of 89 assignments keep the sign, item019 ties and item098 reverses. | The range −0.0170 to +0.1230 assigns no probabilities to the cases. |
| Could a different task drive it? | All 25 single-task deletions retain the sign. Each also permits a one-file reversal. | These checks overlap. |
| Can a targeted proof help? | [Item098](../93_check_gold_contract_on_the_single_rank_reversing_file_start_30Dec2026_end_30Dec2026/RESULTS_contract_coverage.md) covers all five main reference requirements. | Other statements could still be wrong. |
| Does the pooled trend hold within tasks? | The exact upper tail is 120/2,304 (Holm p = 0.1042). Excluding three tasks gives 12/24 (Holm p = 0.5000). | Only four tasks and one task, respectively, can change the statistic. |
| Could compilation settle it? | No new false assertion was verified. Only 78 of 89 unflagged files finished before timeout. | An absent obligation can pass unnoticed. |

## Which files matter most?

The [ordered list](bounds.json) begins with item098 and item019. For a fixed number of possible misses the denominator of the paired difference is fixed. Adding one missed defect changes its numerator by the difference in that file's doubled risk ranks. The observed numerator is 84, so −109 reverses it and −84 ties it. This gives the two cases directly without training another judge.

The [budget proof](RankBudget.lean) checks that even an optimal 33 negative audits would leave a nonpositive difference possible. Definitively clearing the 34 most adverse files would suffice, provided the four rejected flags are correct. This is a planning bound. No such clearance is claimed.

## Evidence

The [frozen plan](PREREG.md) used previously examined ratings and forecasts. [Numerical analysis](analysis92.py) and [independent checks](test_exp92.py) agree on all 1,254 endpoints. [Original-file diagnostics](replay.json) retain the 12 timeouts in the full panel and the original Fibonacci error. The [isolated package](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/appendix_h.zip) reproduces the ranking analysis and both proof checks from reduced inputs.

[Run record](results.md) · [Dated Google Doc](https://docs.google.com/document/d/1TgQybJdr1_5gZq0szhU2mi1xyD_rhWrx2plfNyoT2jc/edit?tab=t.vky9e2cigzmv) · [Paper](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/00_main.pdf) · [Supplement](https://github.com/brando90/trustworthy-theorem-judges/blob/main/paper_latex/ICML_2027_Trustworthy_Judges/00_main_supplementary.pdf)
