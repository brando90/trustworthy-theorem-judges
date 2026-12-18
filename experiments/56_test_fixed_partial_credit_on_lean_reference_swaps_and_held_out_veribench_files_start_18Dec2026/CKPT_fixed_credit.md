# Fixed partial credit, 12-18-2026

Created: 12-18-2026 13:55 CST
Last updated: 12-18-2026 14:20 CST

## Goal
Test the original and fixed scoring rules on the same reference pairs. Codex owns execution and both records.

## What ran
Lean 4.22 compiled the three original files and checked 12 new theorems. The [protocol](PROTOCOL.md) specifies the 48 prompts. Included plans only, zero paid budget. Vals Codex Pro had 34% weekly, personal Claude Code had 51% weekly on the refreshed picker. Keep a 20% reserve and run one CLI request per client at once. Browser-only Gemini Ultra gives no percentage. Check visible mode and stop on a limit. No paid fallback or change of model.

## Results
No new scores yet. Twelve matched responses available from experiment 55.

## Stuck / blocked
No overlap identified. [Asked UB9CW to reserve this panel](https://github.com/brando90/agents-config/issues/68#issuecomment-7851670946). No reply yet.

## Next steps
[p 8/10] Run `python3 panel.py` before admission. Keep one writer per response log.

## Brando to-do
None.

## Log
12-18-2026 13:55 CST -- Selected three disjoint public files from the current source tree.
12-18-2026 14:07 CST -- Verified toy controls. Gemini temporary mode reverted to Auto, so use fresh standard chats and verify Neon High. No measured calls yet.
12-18-2026 14:20 CST -- Claude Opus 5.5 max completed one light review after Fable timed out. Implemented test-only decision logic, neutralized the reliability target, pinned the code, added web collection and setting checks, and isolated the Claude prompt. Seven tests passed. Browser history remains a possible confound.
