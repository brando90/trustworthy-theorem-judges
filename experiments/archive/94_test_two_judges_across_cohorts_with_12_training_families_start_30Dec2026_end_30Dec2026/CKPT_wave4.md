# Training cohort and proposed judges (12-30-2026)
Created: 12-30-2026 23:09 CST
Last updated: 12-30-2026 23:38 CST

## Goal
Stress-test the Experiment 39 recipes without opening the reserved human study.

## What ran
Read 93bc7fd9 and the prospective amendment. Codex (vals-codex / codexd-vals) owns this run, notifications and cleanup of ~/.worktrees/trustworthy-theorem-judges/w4-vals-1230. Dirty ~/trustworthy-theorem-judges left intact. Small numerical fits on one local CPU thread with existing dependencies, no GPUs, no paid calls. Allow 20 minutes for fits and reserve 25 for verification. Included-plan allowance unknown. One Stanford Claude review, Grok fallback only on failure.

## Results
All 2,150 fits returned forecasts on the opened 445 ratings. The distributional transfer gap versus averaging is +0.03304 [0.01982, 0.04865] with 25 families and Bonferroni intervals. Ordinal nonconvergence in 453/1,075 fits makes decisions provisional.

## Stuck / blocked
Prospective ratings require sample-size sign-off and two harness checks. No Antigravity calls allowed.

## Next steps
Historical analysis complete. See [results](results.md) for reproducible commands. No cluster jobs to harvest. Keep the prospective roster sealed.

## Brando to-do
Choose the prospective claim, precision and workload before any new human collection.

## Log
12-30-2026 23:09 CST -- Checked Wave 3 on main and froze the design before new fits or tests.
12-30-2026 23:12 CST -- 7cbfa4fe on main before all refits. Input hashes and score controls passed. Run start accepted by SMTP. First four blocks recorded.
12-30-2026 23:14 CST -- All 25 blocks complete. Four positive conditional intervals. No new spend or jobs.
12-30-2026 23:23 CST -- Isolated numerical package reproduced 4,710 fits, all six contrasts and all optimizer counts. Main text ends on page 8. Supplement 56 pages and report 89 pages.
12-30-2026 23:33 CST -- Archived after isolated replay, 314 tests and 49 subtests passed. Corrected printed rounding of the older target to 0.12564 and verified both PDFs and report. [Dated notes](https://docs.google.com/document/d/1GM-v0R-TIqbNKJSktfu-jUbgvT3zsvM3bVm3YezdcwY).
12-30-2026 23:38 CST -- [Light QA](../../../paper_latex/ICML_2027_Trustworthy_Judges/qa/qa_wave4_12-30-2026.md) passed with two documentation findings. Added the convergence caveat to the paper and pinned both plans in the archive index. Rebuilt both paper PDFs and the report. No active jobs.
