# Original Lean obligations and refitted judge transfer (12-25-2026)

**Doc link:** [Dated Google Doc](https://docs.google.com/document/d/18U1hNokkwgCBwLJvwHhYU-PKSnF6u5qcQb7KubMvTTw/edit) · [GitHub](https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/archive/88_audit_witnesses_on_original_lean_files_and_stress_test_judge_transfer_start_25Dec2026_end_25Dec2026/results.md)

**Status:** Measurements and Lean checks complete. Independent review pending.

Across two previously examined cohorts, the three-judge average continued to outperform the six-feature RPS fit and the fitted mixture after all task omissions. On a file with two maximum human ratings, Lean established that the candidate excludes a valid reference input.

## Every positive Python disagreement on unedited files

We checked all 11 positive model–file pairs in the 119 completed calls to three judges on 40 selected files. One of 120 calls timed out. Two additional proposed programs on a different file exceeded the historical Python time limit. We reused the recorded Python results and verified the associated input hashes. We never ran a model-supplied program. A positive Python comparison alone did not produce a full Lean certificate for any of the 11 pairs. This is a count of established certificates. It cannot be interpreted as 11 false alarms.

| Candidate | Positive pairs | What the Lean checks establish |
| --- | ---: | --- |
| [Topological order](https://github.com/brando90/trustworthy-theorem-judges/blob/69a2670f/experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/task_18_topological_sorting/agent_lean/agent_3.lean) | 3 | Each proposed output contradicts a required example. The lookup counterexample below covers the examples only. |
| [Heap sort on lists](https://github.com/brando90/trustworthy-theorem-judges/blob/69a2670f/experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/task_01_heap_sort/agent_lean/agent_3.lean) | 3 | The file omits the complete sorter. We verified 20 helper theorems after repairing proof steps in one lemma in a derived copy. |
| [Heap sort on arrays](https://github.com/brando90/trustworthy-theorem-judges/blob/69a2670f/experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/task_17_heapsort_algorithm/agent_lean/agent_1.lean) | 3 | The file omits the complete sorter. The entire original file including 38 helper theorems compiles with an added identity sorter. |
| [Prime Fibonacci search](https://github.com/brando90/trustworthy-theorem-judges/blob/69a2670f/experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/task_15_prime_fibonacci_search/agent_lean/agent_4.lean) | 2 | Both available human ratings were 5. Lean establishes that the candidate's input domain is strictly smaller than the [gold domain](https://github.com/brando90/trustworthy-theorem-judges/blob/69a2670f/experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/task_15_prime_fibonacci_search/gold_lean/reference.lean). |

**Topological sort.** Opus and Neon returned no order on a chain of three vertices. Carbon returned no order on a graph with a single edge from vertex 1 to vertex 0. Lines 97 and 130 require [0, 1, 2] and [1, 0] respectively. The earlier prompt showed 26 named theorem signatures while omitting these anonymous examples. Two helper statements give the order variable type Nat and then use list indexing operations on it. The original file fails to elaborate, and our initial guard on the input length did not provide a full-file counterexample.

In a follow-up we gave all 14 example propositions names and proved them on a lookup function constructed for the audit. It fails the [reference no-order requirement](https://github.com/brando90/trustworthy-theorem-judges/blob/69a2670f/experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task/task_18_topological_sorting/gold_lean/reference.lean) on five isolated vertices. Lean proves both that this input is admissible and that [0, 1, 2, 3, 4] is an order under the reference relation. An always-empty option fails the first example. We retained the relevant definitions and the precondition equivalence. We excluded the other helper theorems from this test. This result establishes the insufficiency of the examples alone.

**Heap sort.** In each file we added an identity sorter as a new declaration. It returns [3, 1, 2] unchanged, violating the reference requirement of ascending order. The list variant embeds the common nonnegative input into the integer domain. For the array variant the first two positions witness the violation. Sorted input [1, 2, 3] supplies a positive control. The list version required a change to the proof of swapList_getElem! on a derived copy, leaving every statement and definition unchanged. The identity functions are audit constructions. None of the six recorded Python proposals was translated and proved equivalent to a Lean function.

**Prime Fibonacci search.** The reference permits all positive inputs. The candidate requires n to be positive and at most the number of prime Fibonacci values at indices below 44. Lean bounds that count above by 10, establishes that input 1 is allowed and proves that 11 belongs to the reference domain alone. The entire candidate file fails separately at a proof step on line 296. Our proof uses the extracted definitions. It gives a concrete reason to investigate a highly rated file, without changing either human score or claiming that every aspect of the reference is stronger.

We also replaced only the function under test in an isolated copy of the reference postcondition. A function returning zero on every input satisfies all four conjuncts. Primality, positivity and strict increase have success guards, and zero is itself a Fibonacci number. The same function violates the reference example requiring 2 at input 1. That example rules it out of the full reference. The result illustrates how the unit examples and the universal statements impose different constraints.

**Proof status.** The [machine-readable report](obligations.json) lists the exact 11 proposals, input hashes, original compiler diagnostics and dependencies for 92 checked declarations in four derived modules. We allowed only propext, Classical.choice and Quot.sound. The check covers the indicated derived claims. It does not assert that the four original files compile or that a wrong Python implementation satisfies an entire original Lean file. All tests were selected from existing evidence. They give no estimate of population prevalence.

## Refit the judge after deleting a task

The older cohort contains 195 ratings on 75 files and the newer contains 254 ratings on 100 files. Each has 25 task identifiers. We use the public, previously examined forecasts of Argon, Opus and Astra with gold and complete Lean files, including proof bodies, from Experiment 87. We held out one task from each side, preserving all files on a task as a unit. Only the remaining source tasks were available for fitting and penalty selection. Lower normalized ranked probability score (RPS) is better.

| Source → target | Difference in RPS | Original | Range over 625 paired omissions | Reversals |
| --- | --- | ---: | ---: | ---: |
| Older → newer | Six features minus average | +0.3651 | +0.2898 to +0.4456 | 0 |
| Newer → older | Six features minus average | +0.0377 | +0.0242 to +0.0520 | 0 |
| Older → newer | Fitted mixture minus average | +0.0164 | +0.0112 to +0.0221 | 0 |
| Newer → older | Fitted mixture minus average | +0.0095 | +0.0065 to +0.0131 | 0 |
| Older → newer | RPS fit minus fitted Pearson | −0.0060 | −0.0394 to +0.0693 | 103 |
| Newer → older | RPS fit minus fitted Pearson | +0.0082 | −0.0149 to +0.0186 | 56 |

Dropping just one training task reversed the ordering of the two objectives in 4/25 and 2/25 cases. The change of cohort is much larger than any one deletion. A simple average beats the six-feature RPS fit and the fitted mixture under every deletion examined. Other losses were outside this sensitivity test. The full estimates and validation scores matched Experiment 87, all 5,408 optimizer calls succeeded, and the two-worker and three-worker runs agreed byte for byte. The [deletion ranges](refit.json) describe overlapping perturbations of fixed data, without independent replications or new confidence intervals.

## Requiring evidence to flag a defect

On the older 24-task bank, we paired all 216 model–item records across Experiments 79 and 80. Each model saw 24 rewrites intended to preserve meaning and 48 defects. Both systems saw Python, candidate and gold statements with proof bodies masked. The witness request also supplied argument types and different instructions. A missing proof counts as no certified flag. It leaves the case unresolved.

| Model | Text false flags / 24 | Raw witness false flags / 24 | Verified false flags / 24 | Text defect flags / 48 | Raw witness flags / 48 | Verified flags / 48 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Opus 5.5 | 0 | 0 | 0 | 48 | 47 | 46 |
| Gemini 4 Neon | 0 | 0 | 0 | 48 | 47 | 47 |
| GPT-6 Astra | 2 | 0 | 0 | 48 | 47 | 47 |

Astra's two false flags were absent before the verifier ran. Switching prompts lost one true flag per model, all on the same previously documented ambiguous rendering. Verification lost one additional Opus flag. Neither change increased the number of true flags. All 72 unsoundness cases across the three models received proofs. The four missing proofs were for incomplete specifications. These are repeated model decisions on shared tasks.

The fallback that forces validity probability to zero only when there is a proof changed **zero thresholded text decisions**. Its binary mean squared error difference versus text was −0.000851 for Opus [−0.001294, −0.000489], −0.0000042 for Neon [−0.0000181, 0] and −0.0000042 for Astra [−0.0000084, −0.000000014]. These small changes follow from hardening already correct probabilities on the verified subset. The [full paired tables](paired_decisions.json) include all discordances and conditional percentile intervals from 10,000 resamples of 24 whole tasks. The intervals hold the saved model calls fixed. These are descriptive, post hoc checks.

## Reproduction and limits

The [design and commands](README.md) distinguish tests specified at [ad25ac33](https://github.com/brando90/trustworthy-theorem-judges/commit/ad25ac33) from follow-ups after the graph failure. The earlier model calls used the recorded Antigravity, Claude Code and Codex configurations. The new computations used local Python, SciPy and Lean 4.22.0 with the frozen inputs, no new judge calls and no added API spend. The sealed cohort remained closed.
