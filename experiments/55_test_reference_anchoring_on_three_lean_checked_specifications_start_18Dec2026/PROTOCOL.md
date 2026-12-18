# Does a formal specification judge favor a matching reference? 12-18-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/55_test_reference_anchoring_on_three_lean_checked_specifications_start_18Dec2026/PROTOCOL.md>

**TLDR:** Keep each candidate fixed. Change only the displayed Lean reference. Check whether a judge penalizes an equivalent formulation or misses an actual defect. This is a small, deliberately simple diagnostic on previously seen tasks.

## As of 12-18-2026, before measurement

[Paired anchoring study, fork access required](https://github.com/brando90/judge-reference-anchoring/tree/main/experiments/09_test_fsc_reference_anchoring_with_lean_equivalence_start_18Dec2026) · [Original proposal](../archive/does_a_gold_reference_help_or_bias_a_theorem_judge/README.md) · [Run record](results.md)

**Hypothesis and decision.** A matching reference may increase the expected 0–5 rating of a fully covering candidate. Within task, subtract the rating under the other reference from that under the matching one for each full candidate, then average both differences. Average the three tasks equally. Flag a match advantage for follow-up if the mean reaches the proposal's 0.5-point threshold. A smaller value misses this screen. Zero or negative differences do not support the directional prediction on these cases. The literal match is a positive control for copying. It does not isolate preference for a style in independently written solutions.

**Defects and reference utility.** For each reference within task, rank both full candidates against both partial candidates using expected ratings. Count wins as 1, ties as ½, losses as 0. The secondary ranking gain is the average of the two single-reference win rates minus the no-reference win rate. A positive value means better discrimination. Report the counts of partial candidates given the integer rating 5 and full candidates given less than 5 by arm. Full credit is defined by the rubric. Any such error warrants inspection. Separately report the full-candidate mean with both references (average both orders) minus the single differing reference. The list includes the matching form, so this is not a leave-one-out test.

**Scope.** Training diagnostics only, no differential testing or tuning. No random population sample, human ratings, repeated calls, fitted judges, test inference or significance decisions. Report every task and the descriptive range. Three related tasks cannot support a population confidence claim. This is a reduced pilot of the proposal, not its held-out replication or a replay of a deployed scorer.

## What changes

Use [the original source packet](../09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/) at commit `2c6e19bad0899a16da818185c9b1f1cbb00bd5e8`. The targets below project one mathematical behavior per Python task, excluding implementation correspondence, auxiliary lemmas and off-domain exceptions. They are synthetic diagnostics, not replacements for the human gold files.

| Task | Two complete forms | Defect in both partial forms | Wrong implementation still allowed |
|---|---|---|---|
| 05 factorial | Base and recursion, or equality with factorial | Starting value unspecified | Always return zero |
| 20 integer exponentiation | Base and recursion, or natural power | Only positive bases constrained | Return zero on base zero, even for exponent zero |
| 25 maximum list element | Membership plus upper bound, or membership plus a characterization by all upper bounds | Upper bound alone | Return the maximum plus one |

[Lean 4.22.0](Equivalence.lean) checks both equivalences (full and partial), full implies partial, a satisfying implementation and a counterexample for every task, over arbitrary functions. [Axiom output](axioms.txt) must reproduce. The judge sees the Python source, a fixed English target, the shared factorial definition when relevant, and statement predicates only. Neither proof bodies nor certificates are shown. The predicates come from the checked file with only the outer name changed. The full matching arm repeats the predicate verbatim. The no-reference arm retains the English target. The [rating rubric](../09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/human_judgements_prompt.md) supplies its scope, checklist, 0–5 scale and spam adjustment. The controlled prompt replaces participant logistics and requests six probabilities, an integer and a reason. The mean uses the probability-weighted rating. No partial score is assumed correct.

## Frozen execution

One text-only Codex command-line call per cell, `gpt-6-astra` high, no tools, isolated empty directory and ephemeral context. The 60 [prompt hashes](manifest.json) cover three tasks × four candidates × five displays (A, B, neither, both orders), shuffled with seed 20261218. No model sampling seed supplied. One request at a time, 120 seconds each, 60 measured calls maximum, included subscription only, zero paid budget. Two toy checks outside the study tested entailment and output parsing. Stop on client, tool, model or allowance failure. Retain malformed, missing and failed cells in the denominator, no selective retries. Withhold summaries if incomplete.

Run from this folder with Python 3.11. Verify before measurement with `python3 probe.py` and `python3 -m pytest -q`. The execution owner uses `python3 probe.py run` once with the verified subscription profile and local allowance checker. For offline reproduction run `python3 analyze.py` against the saved `responses.jsonl` and compare to `summary.json`. No inference needed for reproduction.

## Pre-measurement clarification, 12-18-2026

The English targets highlight the starting value, zero base and membership. Without a Lean reference the judge may already rank every pair correctly. The prompt explicitly treats references as equivalent and the English target as authoritative. Both choices could suppress matching effects. A small gap cannot explain away the earlier human-rated peer gap or establish invariance in deployment.

Also report the integer gap, how often the integer falls outside the most probable bins (ties allowed), each full candidate's absolute expected-score difference between the two list orders, and each single-reference mean minus the no-reference mean on full candidates. Order and single-call variation are inseparable. These diagnostics leave the primary contrast, hashes, budget and failure rule unchanged.
