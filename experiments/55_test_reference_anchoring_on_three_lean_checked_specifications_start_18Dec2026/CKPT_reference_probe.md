# Reference swap pilot, 12-18-2026

Created: 12-18-2026 11:44 CST
Last updated: 12-18-2026 11:59 CST

## Goal
Measure matching credit and defect detection. See [protocol](PROTOCOL.md). One owner for both projects, Codex.

## What ran
As of 12-18-2026 Lean compiled all 16 axiom-checked theorems. Seven initial tests passed. A toy implication and an explicit score-format check passed. The refreshed subscription picker selected Vals Codex (35% left at 11:40 CST, resets 12-22 UTC). Keep 20% in reserve. One process, serial, stop on failed allowance check, no paid fallback.

## Results
Running. One call per prompt, 60 maximum, no paid budget.

## Stuck / blocked
No overlapping run identified. [Coordination request](https://github.com/brando90/agents-config/issues/68#issuecomment-7848382130).

## Next steps
[p 9/10] After the final receipt run `python3 analyze.py` and verify the summary against the raw files.

## Brando to-do
None.

## Log
12-18-2026 11:44 CST -- Prepared the frozen diagnostic after checking the existing studies.

12-18-2026 11:58 CST -- Light review by Claude Opus 5.5 max on c8fd16c8 and 70b4056 identified no critical issues. Fixed runner settings validation, added order and integer diagnostics, clarified scope and corrected the test count. The two earlier Fable attempts and one blocked Opus attempt returned no review. Personal retry authorized by Brando.
12-18-2026 11:59 CST -- Pushed both protocols to main and started serial measurement at d81e8343. All 11 tests passed. First response valid. Codex owns the launch and completion notices.
