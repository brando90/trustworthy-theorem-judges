**The experiment is worth running after fixes; “cue-free” is not established.** I reviewed [commit bc5eb3d](https://github.com/brando90/trustworthy-theorem-judges/commit/bc5eb3d) and ran small Python checks. No Lean verification or judge calls were run.

**1. Shortcuts: the gate is insufficient.**

The crossing correctly forces program-only and spec-only scorers to 0.5; additive combinations also cancel. Arbitrary two-text interactions survive.

A concrete synthetic counterexample satisfying the pair-selection conditions:

- Canonical: `f x := if x == 0 then 2 * 4 + 10 else x`.
- A changes `2→3`; B changes `4→5`.
- Discriminating outputs: **22 versus 20**, canonical **18**; shared inputs **7 and 8** return themselves.
- Every implemented scalar gate scores **0.5**. G3d also cannot discriminate: its feature vectors are identical across programs for each spec.
- The textual association **“first multiplication factor is 3 iff the discriminating output ends in 2”** identifies controls perfectly: crossed win **1.0**, without evaluation.

These are checked synthetic feature/score results, not measured bank performance or Lean-verified examples. They demonstrate a blind spot, not that the actual bank exceeds 0.65.

Add position-sensitive literal/operator contexts × output-token/digit features, signed-value relations, and a shallow nonlinear classifier. Add shared-obligation residual/direction features: shared obligations cannot label specs alone, but can supply anchors for two-text shortcuts. G3a–c catch some literal echo/proximity; they discard position and much relational structure. Report operator-specific results so opposing shortcuts cannot cancel in aggregate.

**2. Claim: honest and useful as an elementary capability test.**

Suggested wording:

> “We evaluate program-conditioned validity judgments for finite concrete Lean input/output obligations, using a crossed design that balances individual program and specification texts and controls for preregistered shallow baselines.”

This tests a necessary capability of a soundness judge. It does **not** establish universal specification soundness, completeness, freedom from shortcuts, or the judge’s reasoning mechanism. As a top-venue contribution, it is a diagnostic component; success on these examples alone would be insufficient evidence for broad formal-specification judgment.

**3. Labels: fresh, complete tier-1 proofs are strong; bookkeeping is not.**

Properly checked equality/inequality goals protect against malformed `repr`, coercions, and String/Char escapes: Lean rejects malformed terms or proves the actual elaborated statement.

However, `do_label()` checks regex-extracted statements without asserting their count, names, or discriminating index. Zero matches produce “verified” tier 0; partial extraction can misassign the negated obligation and potentially enter tier 1.

`Pre` is copied but neither assumed nor checked, and omitted from proof files. Thus obligations are **unconditional**: violating `Pre` does not make their labels wrong, but invalidates an admissible-input interpretation. Remove `Pre`, or prove it for every selected input and validate the complete declaration context.

Keep `native_decide` sensitivity-only and inspect transitive proof axioms; it extends trust beyond kernel reduction. [Lean documentation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

**4. Statistics: baseline right; decision rule inconsistent.**

Constant probability **0.5** is correct for complete balanced quadruples: Brier loss **0.25**, cross-entropy **log(2)**. Task-cluster resampling correctly respects dependent edges.

Your verdict regions overlap: a hypothetical crossed-win interval **[0.54, 0.59]**, with the other confirmation conditions satisfied, meets both CONFIRMED and REFUTED. Code silently prioritizes CONFIRMED. Separate above-chance evidence from practical adequacy, or use **0.60 for both confirmation’s lower-bound threshold and refutation’s upper-bound threshold**.

Other corrections:

- Fit standardization inside each leave-one-task-out fold; global scaling leaks held-out feature information. [Scikit-learn guidance](https://scikit-learn.org/stable/common_pitfalls.html)
- Recompute the best-aligner maximum within paired bootstrap replicates, or prespecify the comparator. Include inverse G3d, which the gate tests but the judge comparison omits.
- Learned-baseline uncertainty is omitted when bootstrapping fixed out-of-fold predictions; qualify that interval or resample/refit the procedure.
- Crossed win uses complete tasks, proper scores use available cells, and edge summaries admit partial tasks. Require consistent primary populations and explicit failure handling.
- Make decisions using unrounded values.

**5. Further consequential implementation gaps.**

The full runner **never enforces the gate**. Labels are reused by ID after rebuilding, and judge responses are resumed by ID despite recorded prompt hashes. An amendment can therefore inherit proofs or responses for different text.

G3e implements hidden mutation metadata × raw value, not the preregistered rule. G2’s token-bag logistic is absent. Character mutation scans unmasked strings; equal representation length does not guarantee one changed token. `EXCLUDE` is enforced by the launcher, not by `build()` over existing files.

**Snapshot:** Synthetic shortcut crossed win **1.0**; implemented gate rows **0.5**. No bank accuracy measured.

**TLDR-end:** [TTJ: Exp 54] **GO-WITH-FIXES — before freezing or calling judges.**

1. **[10/10]** Enforce a passing gate bound to immutable bank, proof, prompt, and configuration hashes.
2. **[10/10]** Reject incomplete obligation extraction; verify full contexts, discriminating negations, and proof axioms.
3. **[10/10]** Add relational shortcut baselines, reconcile gate code with preregistration, and drop “cue-free.”
4. **[10/10]** Make verdict regions disjoint and predefine incomplete-response handling.
5. **[9/10]** Fix fold-local preprocessing, best-aligner inference, and unrounded decisions.
6. **[9/10]** Resolve `Pre` semantics and freeze the narrow concrete-obligation claim.
