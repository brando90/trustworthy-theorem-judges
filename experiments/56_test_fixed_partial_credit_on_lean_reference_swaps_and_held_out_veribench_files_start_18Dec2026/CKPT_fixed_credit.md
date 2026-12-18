# Fixed partial credit, 12-18-2026

Created: 12-18-2026 13:55 CST
Last updated: 12-18-2026 14:39 CST

## Goal
Test the original and fixed scoring rules on the same reference pairs. Codex owns execution and both records.

## What ran
Lean 4.22 compiled the three original files and checked 12 new theorems. The [protocol](PROTOCOL.md) specifies the 48 prompts. Included plans only, zero paid budget. Vals Codex Pro had 34% weekly, personal Claude Code had 51% weekly on the refreshed picker. Keep a 20% reserve and run one CLI request per client at once. Browser-only Gemini Ultra gives no percentage. Check visible mode and stop on a limit. No paid fallback or change of model.

## Results
Astra and Opus 48/48 each. Held-out reduction 0 and 0.67 respectively. Gemini 15/48 valid. No full-panel comparison. See [results](results.md).

## Stuck / blocked
No overlap identified. [Asked UB9CW to reserve this panel](https://github.com/brando90/agents-config/issues/68#issuecomment-7851670946). No reply yet. Google presented a verification challenge after a service error at case 16. No additional requests until resolved.

## Next steps
[p 8/10] Run `python3 collect.py neon` to identify the next missing case. Check the original chat for Factorial/weakB/A/fixed before resuming. If only a service error was returned, record it and resume this slot once service is available. Never repeat a received rating. Keep one writer per response log.

## Brando to-do
Google verification is pending. The browser requires permission for the specific challenge.

## Log
12-18-2026 13:55 CST -- Selected three disjoint public files from the current source tree.
12-18-2026 14:07 CST -- Verified toy controls. Gemini temporary mode reverted to Auto, so use fresh standard chats and verify Neon High. No measured calls yet.
12-18-2026 14:20 CST -- Claude Opus 5.5 max completed one light review after Fable timed out. Implemented test-only decision logic, neutralized the reliability target, pinned the code, added web collection and setting checks, and isolated the Claude prompt. Seven tests passed. Browser history remains a possible confound.
12-18-2026 14:21 CST -- Both protocols verified on main. Valid first Astra and Opus responses. No duplicate job identified.
12-18-2026 14:32 CST -- Verified both CLI panels. One Gemini clipboard transfer repeated the preceding reply. Recover from the original response in the same chat, without a new call.
12-18-2026 14:39 CST -- First 12 Gemini scores and probabilities inspected in their original chats. Recovered Power/weakA/B/original with rating 3. No regeneration. Used direct displayed-response checks for subsequent cells. Case 16 displayed “I encountered an error doing what you asked. Could you try again?” and no rating. Stopped at verification. No paid calls.
