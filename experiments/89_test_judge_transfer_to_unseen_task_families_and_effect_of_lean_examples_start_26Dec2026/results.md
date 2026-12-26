# Family separation and Lean examples (12-26-2026)

**Status:** RUNNING (started 12-26-2026 11:39 CST)

**Last updated:** 12-26-2026 11:44 CST

| Phase | Status | Record |
| --- | --- | --- |
| Protocol | DONE | [Questions, falsifiers and scope](README.md) |
| Unseen families | DONE | [Paired family comparisons](family.json) |
| Candidate obligations | PENDING | No new proof verdicts yet |
| Example visibility | PENDING | No new ratings or scores yet |

## Does the average still win on families absent from training?

Yes, for both specified fits and both transfer directions on this historical panel. We reproduced the 374 recorded floating-point values from Experiment 87 exactly, including the original target scores. All 416 optimizer calls succeeded. The amendment groups the 50 tasks into 25 families. Seven occur in both cohorts. Removing them from the targets leaves 67 files with 177 ratings. The three-judge average uses existing Argon, Opus and Astra probabilities. Lower individual-rating ranked probability score (RPS) is better. We averaged ratings within file and weighted files equally.

| Source → target | Families / tasks / files / ratings | Average RPS | Six-feature RPS fit minus average | Fitted mixture minus average |
| --- | --- | ---: | ---: | ---: |
| Older → newer | 10 / 10 / 40 / 102 | 0.03409 | +0.37907 [0.31384, 0.43548] | +0.01662 [0.00514, 0.02795] |
| Newer → older | 8 / 9 / 27 / 75 | 0.12289 | +0.02657 [0.00738, 0.05464] | +0.00978 [0.00126, 0.01991] |

All four paired pointwise 95% percentile intervals exclude zero. Each uses 10,000 draws of whole retained target families, holding the trained models fixed. Every deletion of one target family preserves the four signs. There are only eight or ten independent resampling units per direction under the historical grouping. On shared families the mixture interval in the reverse direction includes zero. The two-sided intervals for RPS minus fitted Pearson on the unseen families are −0.00474 [−0.01209, 0.00310] and −0.00404 [−0.01971, 0.01360]. They do not distinguish these training objectives.

Task-family separation is relative to the source fit. Both panels have been examined before. These data cannot establish disjoint solver identities, disjoint raters or transfer to a new human study. The complete score panel includes cross-entropy and total variation alongside RPS. Use [family.py](family.py) to reproduce the estimates.

**TLDR-end:** [trustworthy-theorem-judges: test the remaining claims and reassess ICML readiness] Averaging retains its advantage on the restricted historical targets. Other tests are running.
