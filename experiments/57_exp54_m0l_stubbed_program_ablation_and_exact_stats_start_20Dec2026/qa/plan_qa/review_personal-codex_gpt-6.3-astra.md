**TLDR-start:** [Exp 57: Reviewer 2 preregistration audit]

**Verdict: GO-AFTER-FIXES.**

The question is scientifically worthwhile. H57b provides a genuine behavioral falsifier. H57a is partly tautological and contains a potentially invalid leakage criterion.

**Required fixes before judge calls:**

1. **Derive the crossed-win null.** If winning requires two correct within-spec rankings, independent continuous random guesses win 25% of tasks. Your 10% leakage threshold would falsely flag honest stochastic judges. Define wins, ties, and an exact permutation null.

2. **Acknowledge the mathematical baseline.** Under exchangeable duplicate predictions,
   \[
   E[\mathrm{RPS}_{M0L}]=0.25+E[(p-0.5)^2].
   \]
   Given perfect M1L probabilities, the expected −0.15 improvement follows automatically. This establishes dependence on removed information, not semantic reasoning.

3. **Verify complete prompt identity.** Hash rendered model-visible requests, excluding transport metadata. Check identifiers, ordering, conversational state, and caching. Identical program text alone is insufficient.

4. **Resolve prompt semantics.** Does INSTR54 request soundness of the displayed `sorry` program or inference about the hidden original implementation? The 0.5 calibration target requires the latter interpretation. The `sorry` token itself introduces a potential confound.

5. **Complete statistical preregistration.** Specify CE clipping, undefined correlations for constant forecasts, incomplete-pair handling, intermediate H57b outcomes, and multiplicity across models.

6. **Qualify Clopper–Pearson claims.** Your arithmetic is correct. Coverage requires an appropriate independent-task sampling model. The 64-cell interval is descriptive only.

**TLDR-end:** [Exp 57: GO-AFTER-FIXES] Fix the stochastic null and prompt interpretation before spending calls.