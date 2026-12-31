# Results · Offline Opus harness and Argon label-control audit · 12-31-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/results.md>

**Status:** WIP. Retrospective receipt audit complete. Live harness harmonization, Argon label-control rerun and Experiment 39 collection remain closed.

**Last updated:** 12-31-2026 17:14 CST

This audit supports trustworthy formal specification coverage judging by checking whether saved forecasts record one harness and whether a supplied control label can be recovered from the scoring pipeline.

## Bottom line

The 11-26-2026 Opus export assigns exactly items 091–100, 10/175 rows, to Claude Code and the other 165/175 rows to Antigravity. The Argon label-in-prompt control remains below the 0.99 Pearson gate at recorded `r = 0.621678` on 4 label cases. Saved receipts do not contain the raw Argon control replies, so the miss cannot be attributed to one cause. Experiment 39 stays closed.

## Scientific outcomes from published receipts

These figures are re-reads of dated Experiment 28 receipts at `5da12a5c9feed3cca21a011d4257e2645ab45118`. They are not new model measurements. Ranked probability score, cross-entropy and total variation distance against human ratings were not measured in this audit.

| Check | Value | Denominator and source |
| --- | --- | --- |
| Opus Antigravity rows | 165 | 175 export rows; `h4_agy_opus_11-26-2026.jsonl` |
| Opus Claude Code rows | 10, items 091–100 | same export |
| Shared request-bundle SHA-256 | `542bd9c42f45b3251d9a78e7732d55d33c4eec08c0221f87e9f620fa0b69ae77` | 175/175 rows |
| Cross-harness integer agreement | 3/3 | overlap receipt; 0/10 fallback items included |
| Absolute expected-score differences | 0.41, 0.00, 0.09 | same 3 overlap pairs |
| Argon accepted controls | 20/20 | 4 training tasks × 5 conditions |
| Argon label-in-prompt Pearson | 0.621678 | 4 label cases; gate 0.99 |
| Argon label-in-prompt MAE | 0.6684 | 4 label cases |
| Argon label-in-prompt TVD | 0.4217 | 4 label cases |
| Argon oracle / blank / vacuous / shuffled means | 4.980 / 0.010 / 0.010 / 0.025 | 4 cases per condition |
| Astra and Antigravity Opus label-copy Pearson | 1.0 and 1.0 | same 4-case design |

Uncertainty intervals for the Argon Pearson value are unavailable because the per-case Argon control scores are not in the pinned tree. The overlap differences are a convenience sample of 3 items outside the fallback block.

## What the receipts isolate

- **Opus:** the export records a 165/10 harness split on exactly items 091–100. The runner concatenates the same system and user fields for both lanes, then sends that text as an Antigravity prompt argument or as Claude Code standard input with tools disabled. Submitted prompt bytes, failed attempts and the reason for the fallback are absent. Integer agreement on 3/3 overlap items does not cover items 091–100 and does not show equal distributions: one pair differs by 0.41 expected-score points.
- **Argon:** `n_ok = 20` rules out parse rejection of the recorded panel. Four-decimal rounding of every 2-to-4 rating count histogram changes total variation by at most 0.0003 after renormalization, far below the recorded 0.4217. Argon passed the four directional mean bars, and Opus in the same Antigravity harness recorded label-copy Pearson 1.0. Remaining possible causes are competing grade-versus-copy instructions, Argon-specific delivery or formatting, parser coercion of accepted replies, and item pairing. Experiment 28 Amendment 2 attributes the miss to grading the snippet despite the tag; that attribution is not independently checkable without the missing raw replies.

## Implementation tests

`python3 -B -m unittest discover -s experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026 -v` ran 28 tests. They check prompt bytes, historical `user` rows that already contain the label suffix, signed score direction, Pearson versus distribution match, parser failures and the pinned receipt totals. Synthetic fixtures confer no Experiment 39 eligibility.

## Remaining gate

Experiment 39 still requires Antigravity Opus forecasts for items 091–100, an Argon label-in-prompt Pearson of at least 0.99, and the existing workload sign-off. Any changed H4 features must be re-pinned before collection. Next offline command after authorized captures exist:

```sh
python3 -B experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/audit.py replay < authorized-control-captures.json
```

**TLDR-end:** [trustworthy-theorem-judges: Wave 5 offline audit] The Opus export keeps a 165/10 harness split on items 091–100, and Argon label-copy Pearson remains 0.621678; Experiment 39 stays closed because the raw control replies needed to finish attribution are absent.
