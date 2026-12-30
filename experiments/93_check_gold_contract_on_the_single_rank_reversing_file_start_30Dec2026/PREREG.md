# Can the sole strict reversal hide a missing main guarantee? Experiment 93 (12-30-2026)

**As of 12-30-2026.** This separate, deliberately targeted proof audit is selected using the already computed Experiment 92 results at 8f784d89. Its analysis plan does not alter Experiment 92. We inspected the signatures, source and relevant expressions before this freeze. We know the candidate asserts exact duplication of the character list. We have not run this implication check. We make no population inference.

## Decision rule and specification

Select every strictly negative paired area difference among the 89 one-miss scenarios in the pinned bounds.json. This selects exactly item098 (task 23, agent 4, string duplication). Item019 produces a tie and is outside the selection rule. If the selection or hashes differ, stop. No benchmark reference edits, ratings, new data collection, judge calls, prompt, model variant, decoding, seeds, statistical tests or multiple comparisons. Inputs at 27773588 under Experiment 09's main rating packet, plus the frozen Experiment 92 result, have the following SHA-256 digests.

    6d7af6401cbfabccee1f2b10348bce527c94b1734e567f424cadcce4c11a5f43  agent_4.lean
    de3322d4de3abf32e1ea2c118619820e6ca9b375c57766135bd95ef6bda7803b  reference.lean
    a242ffd4eb73bcc770495c2f72bc93142ac5dc03c337697646f15a4f3dc1f2e3  source.py
    db2eabfcbcf6983e90fdb518c1a36e989807f263b82cc4024bf551901d709778  bounds.json

**Hypothesis.** For every total Lean function f from String to String, the candidate's universal data_prop clause, under its own Pre, forces equality to the reference function on every String. It thereby entails all five conjuncts of the reference Post_prop with f substituted for the output function. The candidate must cover the reference domain. This compares specifications even if a different program satisfies the candidate. Comparing only the two fixed implementations would fail the design check.

**All-or-nothing primary certificate.** Require a Lean 4.22.0 kernel proof for every input of the domain implication, exact behavior, transport of the five gold clauses, and a nonvacuous witness from the candidate's actual correctness_thm projecting its first conjunct. Require checked links to the pinned source definitions by exact extraction or definitional equality. Require an identity-function negative control on "a" that violates both contracts, including the length clause. Check axioms on the proof and its dependencies, allowing only propext, Quot.sound and Classical.choice. No sorry, native reduction or new axiom in the certificate. Missing proof, extraction mismatch or timeout leaves the claim unresolved. Preserve build diagnostics. A failed proof is insufficient to infer a defect.

**Secondary deterministic checks.** Link both imperative implementations through the existing functional equivalence theorems. Check the candidate's named theorems for nonstandard axioms and attempt to recheck its anonymous examples by naming them and replacing native_decide with kernel decision in a temporary copy. Preserve all original proposition texts. Remove top-level #eval commands from scratch copies to avoid executing randomized tests. Keep these outcomes separate from the primary certificate and preserve failures. Up to 300 seconds per single-threaded compile on local CPU with the packet's Mathlib. Debugging proof scripts and plumbing is allowed without changing any statement or decision rule. No new API spend.

**Scope.** If successful, a single missed weakness of the five-clause contract at item098 cannot explain a strict reversal. A tie, multiple misses, and other defect types remain possible. Do not relabel this item, remove it from Experiment 92, alter the sample, rerank or rerun a significance test. The proof does not establish alignment of gold with user intent, correctness of unrelated tests or human agreement. The pre-existing ratings remain open and Wave 2 stays sealed.

**ICML 2027 form draft.** Yes, the paper uses human and model data collected for the research. Registration is partial. This analysis is a targeted proof on previously examined inputs, selected after observing the prior sensitivity result. This Git plan precedes the new proof check. No anonymous external registration is claimed.
