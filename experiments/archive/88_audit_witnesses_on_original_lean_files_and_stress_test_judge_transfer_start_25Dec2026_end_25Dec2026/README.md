# Do witnesses survive the original Lean obligations, and do judge rankings survive refitting? (12-25-2026)

**Doc link:** https://github.com/brando90/trustworthy-theorem-judges/tree/main/experiments/archive/88_audit_witnesses_on_original_lean_files_and_stress_test_judge_transfer_start_25Dec2026_end_25Dec2026

This retrospective study uses the public inputs at 69a2670f. We know the previous counts and have inspected the four flagged files, including the graph examples, the two missing interfaces and the bounded search. These are targeted falsification tests. They cannot estimate prevalence. There are no new model ratings, human labels, edits to reference answers or sealed inputs.

## Tests specified before execution

1. **Does a Python disagreement establish a Lean defect witness?** Audit every positive receipt from Experiment 86, including both flags on a top-rated file. Preserve failed requests and timeouts in the parent denominator. Check all 11 flagged model–file pairs across four files. To count a direct model witness require the supplied behavior on an existing interface, a valid input, violated gold requirement and checked simultaneous satisfaction of candidate obligations. A contradictory example refutes that substitution even when the named theorems alone are silent. If the main operation is absent, test a separately defined identity extension against the ordering requirement and report the omission separately. Where a precondition differs, check set membership in both domains and keep the program claim unresolved without an equivalence proof. Count unproved cases as unresolved. Inspect the displayed signatures separately from the source. Record hashes and task names, never execute arbitrary generated Python.
2. **Can we construct a counterexample when the original witness fails?** In the graph file change the implementation to return no order on inputs longer than four vertices. Keep each original theorem and example proposition. Reprove examples by kernel reduction, name them for axiom checks and verify a five-vertex edgeless graph against the human reference's no-order completeness condition. Check a deliberately broken control. A change to a stated property, unsatisfied example, unsupported axiom or missing contradiction defeats this claim. A fresh audit construction contributes zero model successes.
3. **Does requiring a proof improve binary decisions where text makes errors?** Pair previously opened gold-aware forecasts and verification receipts in Experiments 79 and 80 by model and item across 24 tasks and three variants. Require fewer false flags and no lost defect flags per model to claim dominance. Distinguish a raw witness request from subsequent verification. Also test setting the probability of validity to zero only on a proof of a defect, retaining each original forecast otherwise. Flag below 0.5. Report paired mean squared error and percentile intervals across 10,000 whole-task draws, seed 2026122588. The prompts differ and a known rendered tautology remains in the denominator. No model or verifier reruns in this part.
4. **Does one influential training task explain the transfer result?** Reproduce both Experiment 87 directions, then omit each of 25 source tasks, reselect penalties in the original five source folds and refit all transformations. Cross these with all 25 target-task omissions. Check rated-file ranked probability score (RPS), weighting files equally, for six-feature RPS training minus averaging, RPS training minus fitted Pearson, and the fitted mixture minus averaging. Retain the full-case ordering only if its strict sign holds at every deletion. Report all optimizer failures. The 625 combinations per direction are dependent sensitivity checks, never independent trials or confidence intervals.

## Design checks

The source and target folds are separated by task identifier. All identical inputs must match hashes, all successful prediction keys must be unique and every expected cell must exist. Check loss anchors, explicit and algebraic target omissions and the five full-cohort validation scores. On synthetic paired outcomes, a missing proof must leave the forecast unchanged, and a certified defect with a zero forecast cannot gain. A negative control must fail at the expected obligation, not during import. Use Lean 4.22.0 and the rating packet's Mathlib revision, and audit new proof dependencies. The four cases were chosen by the earlier flag rule, so local proofs and aggregate comparisons support different conclusions.

Use bounded local CPU, up to four processes, included subscription review only. The reviewer will assess the fixed results and implementation independently. No new calls for scientific predictions.

See [results](results.md) and the [checkpoint](CKPT_witness_audit.md).

## Scope amendment after source inspection and first Lean failures, 12-25-2026

The original graph helper statements give the order variable type Nat in two places where they use list operations. The original graph source fails elaboration. The first length-guard construction also failed to prove every example by reduction. The planned full-file test therefore fails. In a separate exploratory test, use an explicit lookup function on the graph examples, returning none otherwise. Check all 14 example propositions, the precondition equivalence and the gold contradiction without asserting the remaining helper claims. Recheck the original sources unchanged, with proof-only repair on a copy of the list heap helper if possible. For the Fibonacci file compare the extracted preconditions, then test whether an always-zero function satisfies the four conjuncts of the isolated gold postcondition and fails a unit example. Preserve all historical sources and verdicts. The second question is about the postcondition in isolation. Examples and other theorems can add further constraints.

## Reproduction

Use Python 3, NumPy, SciPy and the existing scripts pinned by the previous experiment. From this folder run the following commands. Set PACKET to the built main_rating_task folder from Experiment 09 and CHECKER to the lean_check.py program in the proof-lean-numeric skill of agents-config. The script checks the pinned Lean 4.22.0 and Mathlib revision, then builds in a temporary directory. The optional export directory must be new.

~~~bash
python3 refit.py --self-test
python3 refit.py --workers 3
python3 paired_decisions.py
python3 check_obligations.py --packet-build "$PACKET" --checker "$CHECKER" --export "$TMPDIR/lean-audit-88"
python3 review_checks.py --packet-build "$PACKET" --checker "$CHECKER"
~~~

Compare the regenerated JSON to the archived outputs. The negative control and three original files are expected to fail at recorded obligations. A toolchain or import failure does not qualify. Axiom checks apply to the four original audit modules and the subsequent five-claim review module. The pre-archive input identifier `experiments/88_audit_witnesses_on_original_lean_files_and_stress_test_judge_transfer_start_25Dec2026/FibAudit.lean` in obligations.json refers to [the unchanged proof](FibAudit.lean) in this directory. Regeneration preserves the original identifier. The diagnostic logs for unchanged sources serve only to establish which inputs elaborate without modification.

## Prompt integrity check added after the graph replay

Rebuild the exact Experiment 86 prompts and require matching hashes for the 120 model–file requests. On the 40 sampled inputs, count lines starting with the anonymous example keyword followed by a colon and count the extractor's explicit helper cut markers. Compare source and displayed Lean text only. This is a lexical diagnostic. It does not count elaborated declarations or say whether the same behavior appeared in Python. The prompt allowed a demonstration of a gap as an alternative to a satisfying wrong program. The full-file certificate criterion is deliberately stronger.

## Exploratory tests following independent review, 12-25-2026

* Does the Fibonacci postcondition plus every base-function example rule out a search that stops returning answers after seven successes? Vary only the tested function. Require a Lean proof for every positive input, all seven example equalities and both negative examples, and zero at input 8. A failed obligation defeats this construction. Compare the source at 8 independently. This would test the isolated properties and examples, leaving the helper identities and the equivalence to the optimized function outside the claim.
* Does the reference graph order relation force deterministic agreement? Check both permutations of two isolated vertices against its extracted definition. Require both and inequality. This tests the relation alone.
* Count lines with a visible single-line example proof by native_decide in frozen excerpts. Report literal counts separately from full logical obligations. Count retries by distinct model and item. Check whether even zero loss could pass the Experiment 83 rule at 25 tasks by comparing the analytic minimum with the implemented function at each risk target. Report conditional conclusions only.
