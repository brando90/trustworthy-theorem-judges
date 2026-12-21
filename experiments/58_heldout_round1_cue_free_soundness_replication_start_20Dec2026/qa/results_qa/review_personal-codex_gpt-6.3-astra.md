Verdict: ACCEPT-WITH-FIXES

I independently reproduced the [frozen gate analysis](https://github.com/brando90/trustworthy-theorem-judges/tree/994b2d4318bcd9be3db23be375ef827f095db350/experiments/58_heldout_round1_cue_free_soundness_replication_start_20Dec2026). The SHA-256 matches exactly. All reported estimates and intervals match across 36 tasks and 144 cells. Exactly 2/44 scorer rows fail, both with upper bounds of 0.6667 > 0.65. The original `gate58_round1.json` remains uncommitted. The hard stop is correct.

**Four fixes before committing**

- **Remove the causal overclaim.** Leave-one-task-out anti-correlation is a plausible explanation, not an established artifact. Equally balanced `cmp_lt` and `minmax` families produced forward forest scores of 0.1250 and 0.7917 respectively. Both failing intervals include chance, which neither establishes nor excludes exploitable cues.
- **Remove “require N ≥ 48.”** No power analysis establishes that threshold. Present 48 as a proposed design choice. The bootstrap intervals are per-scorer, without simultaneous coverage.
- **Correct provenance.** Amendment 01 and the bank were committed together. Disclose that `analyze58.py` hardcodes `g3f=0` and differs from the amended operator-feature list. Commit the complete gate JSON alongside the report.
- **Narrow the conclusion.** Explicitly state that zero judge calls leave Experiment 54 neither replicated nor refuted. Remove “high-value” and the implication that Experiment 59 will break the ceiling.

**TLDR-end:** [Exp 58: results audit] The numerical verdict stands. The causal explanation needs qualification. Read-only permissions blocked the completion log.
