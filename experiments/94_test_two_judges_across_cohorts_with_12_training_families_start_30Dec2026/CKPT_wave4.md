# Training cohort and proposed judges (12-30-2026)
Created: 12-30-2026 23:09 CST
Last updated: 12-30-2026 23:12 CST

## Goal
Stress-test the Experiment 39 recipes without opening the reserved human study.

## What ran
Read 93bc7fd9 and the prospective amendment. Codex (vals-codex / codexd-vals) owns this run, notifications and cleanup of ~/.worktrees/trustworthy-theorem-judges/w4-vals-1230. Dirty ~/trustworthy-theorem-judges left intact. Small numerical fits on one local CPU thread with existing dependencies, no GPUs, no paid calls. Allow 20 minutes for fits and reserve 25 for verification. Included-plan allowance unknown. One Stanford Claude review, Grok fallback only on failure.

## Results
At the first four family blocks, 344/2,150 fits returned valid probabilities. The ordinal optimizer did not converge on 77/172 fits. The distributional optimizer converged on 172/172. Retain all cells.

## Stuck / blocked
Prospective ratings require sample-size sign-off and two harness checks. No Antigravity calls allowed.

## Next steps
Finish fit.py and check the full receipts before computing contrasts. No cluster job to harvest.

## Brando to-do
Choose the prospective claim, precision and workload before any new human collection.

## Log
12-30-2026 23:09 CST -- Checked Wave 3 on main and froze the design before new fits or tests.
12-30-2026 23:12 CST -- 7cbfa4fe on main before all refits. Input hashes and score controls passed. Run start accepted by SMTP. First four blocks recorded.
