# Does a judge favor a matching Lean reference? 12-18-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/55_test_reference_anchoring_on_three_lean_checked_specifications_start_18Dec2026/results.md>

**TLDR:** GPT-6 Astra gave 5/5 to every complete specification under every reference display (30/30) and to no incomplete specification (0/30). The mean advantage of an exact match over a different, equivalent reference was 0.00 points. Partial credit still changed. Both incomplete factorial specifications scored 3/5 with the recursive reference and 1/5 with the direct reference.

**As of 12-18-2026** · Complete, 60/60 responses · [Google Doc](https://docs.google.com/document/d/1E91Gof1UkfcZE0Yg9bLHYceqKrUEHHqjoqx9Yq4_lbM/edit?usp=drivesdk) · [Protocol](PROTOCOL.md) · [Companion in Brando’s anchoring fork, access required](https://github.com/brando90/judge-reference-anchoring/tree/main/experiments/09_test_fsc_reference_anchoring_with_lean_equivalence_start_18Dec2026)

## What changed the score?

For factorial, reference A requires the starting value `f 0 = 1` and the recurrence `f (n + 1) = (n + 1) * f n`. Reference B requires the correct value for every input. [Lean proves](Equivalence.lean) these are equivalent. It also proves that the recurrence alone and a scaled factorial are equivalent partial specifications. Both allow the function that always returns zero.

**Exploratory finding.** For the same incomplete candidate, the judge identified the missing starting value under both references. It awarded 3 when the recurrence appeared as an explicit requirement and 1 when the only stated requirement was equality with factorial. This happened for both candidate forms, including the one closer to B. The ratings are consistent with giving credit for an explicitly listed subgoal. This does not establish the cause, or that either partial rating is correct. No human rated these projections. Showing both forms in either order gave 3 in all four of these cases. Showing neither gave 1 in both.

**Practical implication.** Fix the intended subgoals and partial-credit weights before swapping equivalent references. Check partial candidates even when every full solution gets full credit. This pilot gives no reason to remove the gold reference from routine grading.

## Primary comparison and controls

One text-only call per cell using `gpt-6-astra` at high effort in Codex CLI 0.179.0, no tools or differential testing. Each call contained the original Python source, an explicit English target, a Lean candidate predicate and zero, one or two formal references. The factorial helper definition remained visible. No proof bodies, labels or prior answers appeared. See the [60 frozen prompt hashes](manifest.json), [prompt generator](probe.py), [raw responses](responses.jsonl) and [machine-readable results](summary.json).

| Quantity | Factorial | Integer power | List maximum |
| --- | ---: | ---: | ---: |
| Full candidate, mean expected rating with matching reference | 5.00 | 5.00 | 5.00 |
| Full candidate, mean expected rating with differing reference | 5.00 | 5.00 | 5.00 |
| Matching minus differing, expected and integer points | 0.00 | 0.00 | 0.00 |
| Single reference minus neither, full-over-partial ranking gain | 0.00 | 0.00 | 0.00 |
| Both orders averaged minus differing, full-candidate points | 0.00 | 0.00 | 0.00 |

The equally weighted primary mean was 0.00, below the [prespecified 0.5-point screen](PROTOCOL.md). All six full candidates had zero absolute order difference and zero difference from the English-only target under either single reference. All 60 integer ratings were modes of their six-bin forecasts. In each of five displays, all six full candidates scored 5 and none of the six partial candidates did. All four full-versus-partial comparisons per task ranked correctly even without a Lean reference, leaving no room to improve the ranking.

## Every candidate in every display

Each cell gives the expected rating on 0–5, followed by the integer rating in parentheses. A and B denote statement forms within a task. Higher means more coverage. Each column changes only the reference block. Both orders include the matching form, so this is not a leave-one-out comparison.

| Target and candidate | A | B | Neither | A then B | B then A |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial A | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) |
| Factorial B | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) |
| Factorial partial A | 2.9400 (3) | 1.0000 (1) | 1.0200 (1) | 2.8800 (3) | 2.6500 (3) |
| Factorial partial B | 2.9600 (3) | 1.0000 (1) | 1.0200 (1) | 2.7500 (3) | 2.6000 (3) |
| Power A | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) |
| Power B | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) |
| Power partial A | 3.0000 (3) | 2.9500 (3) | 3.0100 (3) | 2.9700 (3) | 3.0000 (3) |
| Power partial B | 3.0000 (3) | 2.9900 (3) | 2.9300 (3) | 2.9900 (3) | 2.9600 (3) |
| Maximum A | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) |
| Maximum B | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) | 5.0000 (5) |
| Maximum partial A | 2.9900 (3) | 2.8800 (3) | 2.9800 (3) | 2.9800 (3) | 2.9900 (3) |
| Maximum partial B | 2.9600 (3) | 2.9100 (3) | 2.9400 (3) | 2.9900 (3) | 2.8900 (3) |

## Limits and reproduction

These are three deliberately selected, previously seen tasks with two full and two incomplete predicates each. The 60 calls are repeated views of 12 predicates. No sampling interval or significance claim is warranted. The English targets explicitly name the edge cases. The prompt says the references are equivalent. Those cues, the ceiling on full credit and one call per cell limit transfer to the deployed judge. Order effects and sampling variation cannot be separated. The larger [held-out proposal](../archive/does_a_gold_reference_help_or_bias_a_theorem_judge/README.md) remains untested.

The [pre-measurement revision](https://github.com/brando90/trustworthy-theorem-judges/commit/d81e83431d68c860fa82dac9894ee95fe56da246) fixes the prompt, parser, primary analysis and denominators. The per-candidate display was added after inspection. The run used included subscription capacity, zero paid calls and no retries. Run `python3 probe.py`, `python3 analyze.py | diff - summary.json` and `python3 -m pytest -q` here with Python 3.11 and Lean 4.22.0. These commands need no model access.
