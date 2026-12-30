# The rank-reversing file and its reference obligations (12-30-2026)

**Doc link:** https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/93_check_gold_contract_on_the_single_rank_reversing_file_start_30Dec2026_end_30Dec2026/results.md

**TLDR:** On the only reversing file, the main clause determines the output for every input. [Dated notes](https://docs.google.com/document/d/1TgQybJdr1_5gZq0szhU2mi1xyD_rhWrx2plfNyoT2jc/edit?tab=t.vky9e2cigzmv) · [Proof commit](https://github.com/brando90/trustworthy-theorem-judges/commit/6b92b897).

[What exactly did the proof rule out?](RESULTS_contract_coverage.md)

**Status:** PROOF VERIFIED, PAPER AND REVIEW PENDING (started 12-30-2026 15:43 CST)
**Last updated:** 12-30-2026 16:03 CST

The only file that could reverse the observed ranking by itself has a clause that fixes the answer for every Lean string. Its candidate specification entails **5/5 reference postconditions**. This rules out a missing main postcondition on that file as the source of a strict one-miss reversal. It leaves a tie elsewhere, other kinds of defect, and multiple misses unresolved.

| Phase | Status | Evidence |
|---|---|---|
| Selection | DONE | [Pre-analysis plan](https://github.com/brando90/trustworthy-theorem-judges/commit/edb38494bf7a1e33051cff6020f8f6f0a8f9911e), deliberately chosen after the [89 scenarios](../92_bound_judge_rank_reversals_under_missed_defects_on_100_files_start_30Dec2026_end_30Dec2026/bounds.json) |
| Contract | DONE | [Proof](Contract.lean), [65 dependency reports](certificate.json), [assembly](check_contract.py) |
| Controls | DONE | Identity fails both contracts at the one-character string "a". The actual candidate satisfies the premise. |

## What the proof establishes

In the duplicate-characters task (item098), the first clause of the candidate's postcondition requires that the output list equal the concatenation of two copies of each successive character. Both preconditions admit every Lean string. For **any** function satisfying that clause, induction on the character list and string extensionality force equality to the reference function. Its five requirements follow for the substituted function, covering the empty string, doubled length, every singleton, preservation of characters and even output length. The proof checks the clauses against the pinned definitions by definitional equality. The candidate's correctness theorem supplies a concrete witness. The two existing equivalence theorems also connect the imperative implementations.

The pinned inputs compiled with Lean 4.22.0 and the Experiment 09 Mathlib revision. Scratch copies omit evaluation commands. The candidate's 24 anonymous examples retain their propositions and use kernel decision in place of native decision where needed. Every checked declaration (10 transfer and control results, 31 named candidate theorems, 24 candidate examples) depends on at most the standard axioms. Three linter warnings in the reference source remain in the receipt. The initial dependency query dropped a trailing question mark from dupList_get? and returned 64 reports. Preserving the identifier yielded 65/65 and an identical repeat. No statement or benchmark file changed.

This is a logical implication on one selected case, with no sampling interval or p-value. We did not reclassify the file, rerank the judges or certify alignment between the reference and all user requirements. New paid API cost was $0.00.

**TLDR-end:** [trustworthy-theorem-judges: Wave 3] One selected file, all five reference clauses covered. No population accuracy claim.
