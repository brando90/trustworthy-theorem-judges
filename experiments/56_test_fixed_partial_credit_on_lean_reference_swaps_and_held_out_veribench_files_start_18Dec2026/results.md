# Fixed partial credit under equivalent references, 12-18-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/56_test_fixed_partial_credit_on_lean_reference_swaps_and_held_out_veribench_files_start_18Dec2026/results.md>

**Last updated:** 12-18-2026 14:32 CST · [Protocol](PROTOCOL.md) · [Google Doc](https://docs.google.com/document/d/1c3FeHz7Gu_zonCCDd5tC0xbNc1n4GsvgJsCfOstYmyI/edit?usp=drivesdk)

## As of 12-18-2026

| Phase | Status | Evidence |
|---|---|---|
| Input checks | DONE | Three original Lean files compiled and 12 new proof checks passed. |
| GPT-6 Astra high, Codex | DONE | 48/48 including 12 reused. Held-out absolute integer gap 0.00 under both rules. |
| Claude Opus 5.5 high, Claude Code | DONE | 48/48. Held-out gap 0.67 originally and 0.00 with fixed weights. |
| Gemini Neon High, web | IN PROGRESS | Verifying original chat replies before analysis. |

Both completed panels assigned the incomplete factorial candidates 3 vs 1 under the original rubric and 3 vs 3 with fixed weights. On three public VeriBench source files held out from the pilot, the 95% task-bootstrap intervals for original minus fixed gap were [0, 0] for Astra and [0, 1] for Opus. These are descriptive checks on selected tasks. See the [frozen protocol](PROTOCOL.md).

**TLDR-end:** [FSC: reference anchoring] Two judge panels are complete. The third panel is in progress.
