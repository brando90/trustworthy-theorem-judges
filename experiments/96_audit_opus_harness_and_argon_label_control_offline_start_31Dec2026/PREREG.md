# Preregistration · Offline Opus and Argon audit · 12-31-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/PREREG.md>

**Question.** What do the saved Experiment 28 receipts establish about the Opus harness split on items 091–100 and the Argon label-in-prompt failure before Experiment 39?

**Scope.** Use the published Experiment 28 code and dated aggregate and provenance receipts at `5da12a5c9feed3cca21a011d4257e2645ab45118`. Inspect only historical source and public receipt metadata. Use synthetic fixtures for every execution of the prompt, parser and scoring checks. The retrospective audit makes no new scientific measurements.

**Hypothesis and falsifier.** The Opus export assigns exactly items 091–100 to Claude Code. A different item set or an Antigravity receipt for those rows would falsify that provenance claim. The Argon prompt may give competing instructions to predict ratings and copy supplied labels. Exact request and raw response pairs would be needed to distinguish instruction following from a rendering, parsing or scoring defect. The synthetic checks will test those stages independently.

**Decision rule.** Report historical metrics with their recorded denominators and label missing evidence. Treat valid but different returned values separately from malformed responses, request identity mismatches and score-direction errors. Use signed Pearson correlation of expected scores as the historical label check and retain the Experiment 33 minimum of 0.99. Synthetic diagnostics confer no eligibility for Experiment 39. Collection remains subject to the existing harness, label-control and workload decisions. No model calls, ratings, roster access, tuning, refits or other launches are in scope.
