Verdict: GO-AFTER-FIXES

The crossed 2×2 design is scientifically worthwhile. Q tests quantified falsification, while V tests program-dependent reachability. Crossing eliminates purely program-only and specification-only discrimination. However, five issues require correction before freezing.

- **Formal validity.** V permits the tautology `H(y) → H(y)`, which satisfies your current criteria. Require `∃ y, H(y) ∧ ¬C(y)` to establish a genuinely restrictive consequent. For Q, exclude disguised ground equalities. Replace the axiom blacklist with an explicit trusted-axiom whitelist.

- **Cue gate.** Specify the exact gate statistic, tie handling, bootstrap quantile and adversary hyperparameters. Refit learned adversaries within bootstrap replicates, keeping duplicate tasks together. Require family-specific checks because pooled results can conceal opposing shortcuts. Freeze the scorer implementation before Round 1.

- **Statistical validity.** Both nulls are correct under continuous exchangeability (strict wins occur in 4/24 orderings). Ties invalidate the strict 1/6 reference. Clopper–Pearson requires independent, identically distributed Bernoulli trials. Prespecify task-paired, family-stratified uncertainty throughout. Binary RPS is strictly proper. Clipped CE loses strict propriety over unrestricted reports. TVD/ECE are correctly diagnostic.

- **H59a.** Require identical M0L prompts across program variants within each specification. Compare complete paired tasks. Define missingness, intermediate `INCONCLUSIVE` outcomes and multiple-model inference. Require separate family confirmation to claim skill on both. Operationalize “separate models more sharply” using prespecified paired contrasts.

- **H59b.** Fatal endpoint mismatch. Perfectly ordered predictions of 0.2/0.8 yield RPS 0.04, falsely triggering ceiling-breaking. Remove the RPS alternative. Distinguish a single observed ranking failure from statistically supported, practically meaningful headroom.

**TLDR-end:** [Experiment 59: preregistration audit] Amend before freezing. No experimental actions taken. Automatic approval policy blocked the private completion-log update.
