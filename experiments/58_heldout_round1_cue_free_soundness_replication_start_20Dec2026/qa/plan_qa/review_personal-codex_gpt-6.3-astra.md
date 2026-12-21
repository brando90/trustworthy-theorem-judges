Verdict: NO-GO

**The one-shot gate addresses Experiment 54’s explicit redesign loophole, but the preregistration still permits a misleadingly successful replication.**

### Critical findings

**1. Selection and construct validity.** The discrepancy between 36 planned and ≥32 accepted tasks permits discretionary exclusions. Neither the generation procedure nor semantic disjointness is operationally frozen. Gate failure falsifies bank adequacy while leaving judge performance untested. Passing establishes resistance to enumerated shortcuts on synthetic ground equalities. Experiment 57’s ablation also removes operator cues, so it cannot establish semantic reasoning.

**2. The gate has a mathematical blind spot.** Any additive scorer \(s(P,S)=a(P)+b(S)\) achieves exactly 50% crossed wins by cancellation. Several proposed controls are therefore structurally powerless. An operator × output-parity interaction could perfectly discriminate despite identical literal multisets and specification lengths.

The gate may also reject chance-level scorers. For binary task-level wins at 18/36, the theoretical 97.5th bootstrap percentile is 24/36 = 0.667, exceeding 0.65. The one-sided 95th percentile is 23/36 = 0.639. Specify which applies.

**3. Confirmation is dangerously permissive.** Consider every task receiving defective probabilities:

| Sound cells | Defective cells |
|---|---|
| 0.10, 0.51 | 0.49, 0.90 |

This yields Brier 0.1351, cross-entropy 0.4094, crossed wins 75%, and **strict wins 0/36**. Against chance-level baselines, it satisfies every confirmation criterion.

### Six mandatory fixes before execution

- **Freeze construction.** Commit generator, seeds, rejection ledger, deterministic replacement policy, semantic-overlap audit and exact sample size before generation.
- **Strengthen adversaries.** Add operator × output-digit, magnitude, parity, branch and syntax interactions. Balance mutation direction and remove identifying metadata.
- **Prevent leakage.** Group related templates together, fit preprocessing exclusively within training folds, and refit learned scorers during resampling. Separate screening from confirmatory comparison.
- **Validate inference.** Simulate joint gate operating characteristics. Define the crossed null explicitly. Exchangeable continuous scores imply ½ edge wins and ⅙ strict wins. Clopper–Pearson requires independent, common-probability Bernoulli trials.
- **Correct scoring claims.** Brier is strictly proper. Clipping destroys strict propriety over unrestricted probabilities. Define total variation distance and expected calibration error precisely.
- **Repair decisions.** Require a strict-win lower bound, confidence bounds beyond claimed effect margins, uncertainty-based refutation, missingness sensitivity and a prespecified three-model success rule.

**TLDR-end:** [Exp 58: preregistration review] Revise before freezing. No gate or judge calls executed. Private logging was blocked by unavailable write approval.
