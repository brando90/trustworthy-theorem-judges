# Experiment 92 (12-30-2026)
Created: 12-30-2026 15:33 CST
Last updated: 12-30-2026 16:33 CST

## Goal
Test whether missed specification defects change the ranking of review priorities.

## What ran
Checked Wave 2 at 27773588. Local CPU, no cluster jobs or paid calls. Codex owns cleanup of ~/.worktrees/trustworthy-theorem-judges/wave3-53c7 and notices, leaving ~/trustworthy-theorem-judges untouched. Replay began with two workers. The parent process stalled, so 003 and 004 were manually terminated after their deadlines. Resumed at 005 with one worker.

## Results
Among 89 single misses, one reverses and one ties the observed +0.0645 area gap. Exact within-task Holm p = 0.1042 and 0.500. The replay ended with 77 runs without errors, 11 with errors and 12 timeouts. No new labels.

## Stuck / blocked
Twelve timeouts remain unresolved. The adjudicated labels are unchanged. Human collection stays sealed.

## Next steps
No active job or harvest remains. Run python3 verify_numbers.py from archived Experiment 92 to check the receipts and PDFs.

## Brando to-do
Verify consent, compensation and oversight before submission.

## Log
12-30-2026 15:33 CST -- Froze the design before new computations. No outstanding job ID.
12-30-2026 15:38 CST -- Preregistration d01b45eb verified on main. Both inference tests and exact bounds complete, original-file replay in progress.
12-30-2026 15:46 CST -- Kernel-checked the budget lemma and the separate Experiment 93 implication. Switched to one replay worker after timeouts on 001-004. No retries.
12-30-2026 15:58 CST -- Drafted Appendix H and the conditional comparison. Project checks passed. Partial replay receipts preserved, including later timeouts.
12-30-2026 16:03 CST -- Pushed manuscript revision ba13deb3, reproduced the anonymous Appendix H package in isolation with 74 Lean dependency checks. Replay remains active.
12-30-2026 16:10 CST -- All 1,254 exact endpoints matched the taskwise enumeration. Updated the companion Doc and verified its values.
12-30-2026 16:18 CST -- Original-file replay passed item080, including the historical ordering example. Item065 returned six compiler errors. The only direct false evaluation so far is item034, already adjudicated.
12-30-2026 16:26 CST -- Attempted all 100 original files. 77 without errors, 11 with errors, 12 timeouts. Only the known item034 gave a direct false decision. Item094 fails at line 296. Corrected the compilation claim.
12-30-2026 16:33 CST -- Archived results at 39df11d0. Stanford Claude hit its quota before review. Grok 4.7 High completed Light QA (1 model, 1 stage). Narrowed the abstract and checked all three PDFs. No cluster jobs or costs.
