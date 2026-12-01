# Prospective T/A/H split and data-use amendment (11-29-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md>

**Cross-link:** [Experiment 34 Phase 0](../34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/README.md) executed the `$0` CPU consolidation that accompanies this amendment (Wave-2 power script, capped nested-CV diagnostic, Experiment 23 triage, Experiment 31/32 verification). Authority: [PRIORITY_2_VS_4_11-09-2026.md](PRIORITY_2_VS_4_11-09-2026.md) § "Data separation and the pending amendment", and [Experiment 33 PLAN.md](../33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md) §2.1(1).

**TLDR:** This dated amendment freezes disjoint training, validation, and sealed-test *rules* along grouped task families (`T`), solver configurations (`A`), and human raters (`H`). It locks the already-exposed `445`-rating (`50`-task, `175`-artifact) snapshot as development/diagnostic history only (`DEV_HISTORY_445`). That snapshot is not a Wave-2 training, validation, or sealed-test pool, and it cannot be reused to confirm a judge that was fitted or selected on it. Exact new Wave-2 identities are assigned later, before any Wave-2 rating is opened, in a follow-on dated roster that must obey the rules below. This file does not overwrite `config.json`, `PRIORITY_2_VS_4_11-09-2026.md`, or any historical result.

**Status, 11-29-2026:** Prospective governance amendment. No new human ratings, no new model calls, no sealed-test look. Collection ownership stays with Experiment 09.

## Why this amendment is required

[PRIORITY_2_VS_4_11-09-2026.md](PRIORITY_2_VS_4_11-09-2026.md) required a dated prospective amendment before treating strict three-way T/A/H separation as ready. The Experiment 02 `config.json` still does not implement that separation: its training and validation raters share a pool, and its agent transfer design uses leave-one-agent-out rather than three mutually disjoint agent identity pools. Those historical counts stay unchanged.

Separately, Experiments 27–32 have already opened the pooled `50`-task / `175`-artifact / `445`-rating panel (195 old + 250 new), including the Experiment 27 `train`/`val`/`test` split and the Experiment 28 `cv5_fold` draw. Experiment 29 froze `candidate-fsc-v1` as five out-of-fold fits on that panel and stated that it is not a sealed-test judge. Experiment 32 forbade refitting on Experiment 32 residuals and then quoting the same panel as confirmation. Experiment 33 therefore set `prospective_t_a_h_amendment_required = true` and `inherited_445_ratings_governed_by_amendment = true` before any fresh Wave-2 evaluation.

## 1. Locked development-history pool (`DEV_HISTORY_445`)

The following snapshot is frozen as **evaluation/diagnostic history only** (`N_eval`). It is not a training pool, not a validation optimization pool, and not a sealed test for any judge that will be reported as a Wave-2 or Experiment 33 Pillar 2B result.

| Field | Locked value |
| --- | --- |
| Ratings | `445` numeric scores (`195` old + `250` new), the Experiment 28/29 freeze |
| Tasks (`T`) | `50` task families listed below (`25` old + `25` new) |
| Artifacts (`A` instances) | `175` (`75` old = `25×3` `agent0/1/2`; `100` new = `native-heavy-11-11-2026__item001`–`item100`) |
| Splits already used | Experiment 27 `train`/`val`/`test` (`20`/`10`/`20` tasks) and Experiment 28/29 `cv5_fold` (`10` tasks per fold) |
| Source tables | `experiments/28_.../data_11-26-2026/` and `experiments/29_.../data_11-27-2026/artifacts_11-27-2026.csv` |

**Permitted uses.** Reproduce or audit published Experiments 27–32 numbers; run the Experiment 34 capped nested-CV diagnostic; write error analyses that are clearly labeled as opened-panel descriptions; plan Wave-2 sample size.

**Forbidden uses.** Fitting or selecting a judge on this panel and then reporting that judge's score on the same panel, or on any split of these `50` tasks, as a sealed or confirmatory Wave-2 result. Using Experiment 32 residual patterns to invent features, offsets, or tilts that are then "confirmed" on the same `445` ratings. Quietly pooling any later rating on these same `50` tasks into a fresh test.

**Later rating on the same tasks.** Experiment 32 recorded that one additional numeric Experiment 09 rating landed on 11-29-2026 after the `445`-rating snapshot. Any later score on these `50` tasks, including that row, is also exposed history. It may update a live collection count in Experiment 09. It does not reopen a sealed split and must not be folded into `DEV_HISTORY_445` as if the freeze had not happened.

### 1.1 Exposed task families (`T`), all locked

**Old (`25`):** `0_bisect_right`, `0_unsafeCopy_safe`, `13_MyUppercase`, `18_MyFibonacci`, `1_MyAdd`, `1_bisect_left`, `1_unsafeMultiply_safe`, `2_heappush`, `33_MyMinimum`, `3_heappop`, `43_replace_spaces`, `4_json_decoder`, `4_unsafeCounter_safe`, `5_unsafeFormatString_safe`, `9_pathTraversal_safe`, `binary_search`, `bubble_sort`, `humaneval_13__gcd`, `humaneval_31_is_prime`, `humaneval_3_below_zero`, `humaneval_47_median`, `humaneval_8_sum_product`, `insertion_sort`, `merge_sort`, `selection_sort`.

**New (`25`):** `task_01_heap_sort`, `task_02_edit_distance`, `task_03_application_entitlements`, `task_04_integer_string_sequence`, `task_05_factorial`, `task_06_counting_sort`, `task_07_transport_layer_security_downgrade`, `task_08_base32_encoding`, `task_09_sum_of_digits`, `task_10_lower_median`, `task_11_html_escaping`, `task_12_mean_absolute_deviation`, `task_13_primality_testing`, `task_14_statistical_quantiles`, `task_15_prime_fibonacci_search`, `task_16_certificate_hostname`, `task_17_heapsort_algorithm`, `task_18_topological_sorting`, `task_19_string_prefixes`, `task_20_integer_exponentiation`, `task_21_tor_hidden_service`, `task_22_shell_quoting`, `task_23_duplicate_characters`, `task_24_trusted_platform_module_hash_safe`, `task_25_maximum_list_element`.

Wave-2 may not reuse these IDs, nor a renamed or packet-equivalent task (for example a VeriBench `cs_set__heap_sort` that is the same family as `task_01_heap_sort` / `task_17_heapsort_algorithm`).

**Grouped families already inside the locked set** (recorded so future exclusion of equivalents is not item-wise only):

| Group | Members in `DEV_HISTORY_445` |
| --- | --- |
| Bisect | `0_bisect_right`, `1_bisect_left` |
| Heap / heapsort | `2_heappush`, `3_heappop`, `task_01_heap_sort`, `task_17_heapsort_algorithm` |
| Comparison and counting sorts | `bubble_sort`, `insertion_sort`, `merge_sort`, `selection_sort`, `task_06_counting_sort` |
| Safe/unsafe and security-adjacent | `0_unsafeCopy_safe`, `1_unsafeMultiply_safe`, `4_unsafeCounter_safe`, `5_unsafeFormatString_safe`, `9_pathTraversal_safe`, `task_24_trusted_platform_module_hash_safe`, `task_07_transport_layer_security_downgrade`, `task_16_certificate_hostname`, `task_21_tor_hidden_service`, `task_22_shell_quoting` |
| Fibonacci | `18_MyFibonacci`, `task_15_prime_fibonacci_search` |
| Median / quantiles | `humaneval_47_median`, `task_10_lower_median`, `task_14_statistical_quantiles` |
| Primality | `humaneval_31_is_prime`, `task_13_primality_testing` |
| String / text transforms | `13_MyUppercase`, `43_replace_spaces`, `task_11_html_escaping`, `task_19_string_prefixes`, `task_23_duplicate_characters` |

### 1.2 Exposed solver configurations (`A`), all locked

- **Old:** the three public artifact suffixes `agent0`, `agent1`, `agent2` on each of the `25` old tasks (`75` artifacts).
- **New:** the `100` `native-heavy-11-11-2026` artifacts (`item001`–`item100`) produced by the Experiment 09 four-harness frontier packet (Codex / GPT-6 Astra, Claude Code, Grok CLI, and Antigravity CLI / Gemini 4 Argon; Experiment 28 additionally notes that `item091`–`item100` were routed through a different Claude Opus 5.5 harness than `item001`–`item090`). Every one of these `175` artifact identities is exposed.

Wave-2 solver configurations must be **new run identities** (new generation IDs and pinned harness/model versions), not a recycle of these `175` files.

### 1.3 Exposed rater identities (`H`), all locked

This amendment uses **roster IDs only**. It does not list display names.

Locked / excluded from any Wave-2 rater pool:

- May-2026 packet-exposed IDs: `T10`, `T19`, `T23`.
- Experiment 09 sheet recipients of 11-17-2026, per [RATING_FORM_SCHEMA.json](../09_prepare_packets_and_collect_human_ratings_start_28Sep2026/support/RATING_FORM_SCHEMA.json): `A1`, `T01`–`T30`, `V01`, `V02`, `V04`.
- The currently active scored subset (`T05`, `T06`, `T08`, `T10`, `T12`, `V02`, `V04`) is included in that exclusion; it is listed only for completeness.

No rater in that roster may be a Wave-2 training, validation, or sealed-test rater. Historical ratings they already gave remain valid records under their original conditions and stay in Experiment 09 / `DEV_HISTORY_445`.

## 2. Prospective Wave-2 pools

Wave-2 has three mutually disjoint identity sets on **each** axis: `T_train`, `T_val`, `T_test`; `A_train`, `A_val`, `A_test`; `H_train`, `H_val`, `H_test`. An artifact in a pool is a `(task family, solver configuration)` pair whose task family and solver configuration both belong to that pool. A human rating in a pool is given by a rater from that pool. Cross-axis transfer panels, if any, must be defined in a later dated note; they are not created by pooling.

`DEV_HISTORY_445` is disjoint from all six of `T_train/val/test` and `A_train/val/test` and from all three of `H_train/val/test`.

### 2.1 Task families (`T`)

- **Universe:** `veribench@1.3` (and later pinned cuts named in the roster) after excluding every family in §1.1 and every packet-equivalent of those families.
- **Diversification, judge-independent:** prefer harder held-out families (for example IndustrySet / SecuritySet families that are not already in the locked `50`) and explicit frontier effort strata, as required by Experiment 33 PLAN.md §2.2. Do not enrich the sealed test by looking at judge scores or at human ratings.
- **Grouping:** a related family group (the same algorithm under two names, a safe/vulnerable pair, or a statement-level rewrite of the same obligation) stays inside one split. Groups are assigned, not individual near-duplicates.
- **Sizes:** the sealed-test count `m = |T_test|` is **not** frozen to a single integer in this amendment, because Experiment 30's `m = 23` and Experiment 15's `13/49/234` and `37 [3-155]` answer different questions (see Experiment 34 `results/wave2_power_11-29-2026.md`). Planning figures already computed:
  - Experiment 30 point-fixed upper-bound extrapolation vs the set-aware constant crosses `0` at **`m = 23`** (a planning floor, not 80% power).
  - 80% power, two-sided 5%, to detect the Experiment 30 point effect `0.0351` under the SD implied by that 20-task interval, is **`51`** task families.
  - If the scientifically relevant contrast is a small increment over `candidate-fsc-v1`, use the Experiment 15 middle/high rows (`49`–`234` or more).
- The exact `m`, and the exact IDs in `T_train`, `T_val`, and `T_test`, must be written in a follow-on dated roster **before** Wave-2 ratings are opened. That roster may not be revised after test inspection.

### 2.2 Solver configurations (`A`)

- `A_train`, `A_val`, and `A_test` are three mutually disjoint sets of **new** solver-configuration identities (model + harness + generation pin).
- None of `agent0/1/2` or the `native-heavy-11-11-2026__item001`–`item100` files may appear in those sets.
- Primary inference may still be **conditional** on the named frontier systems actually used (Codex / Claude Code / Grok CLI / Antigravity, or a later authorized pin). Their count is not a random sample of future agents. What this amendment requires is identity disjointness, not a claim that four systems represent all solvers.
- Related artifacts from the same solver run must not leak across splits.

### 2.3 Human raters (`H`)

- `H_train`, `H_val`, and `H_test` are three mutually disjoint sets of **new** roster IDs, assigned by the Experiment 09 collection owner after recruitment.
- Every ID in §1.3 is excluded from all three sets.
- The supported population claim must be written in the follow-on roster (who these raters are a sample of). Sparse assignments are allowed; missing tensor entries are absent observations, never zero ratings. The product `T × A × H` is not an independence or precision guarantee.
- Sealed-test ratings are opened once. They do not choose hyperparameters and do not trigger retries.

## 3. What this amendment does not do

- It does not change any published Experiment 22–32 number, split, or verdict.
- It does not treat the Experiment 34 capped nested-CV check on `DEV_HISTORY_445` as a Wave-2 confirmation.
- It does not authorize paid API spend, new frontier judge calls, or a new human-rating round. Those remain gated on explicit user authorization and on Experiment 09 collection ownership.
- It does not freeze a single Wave-2 task count. It freezes the rules and the planning figures.
- It does not implement the Experiment 02 `config.json` three-way split inside that historical file; `config.json` stays as recorded history.

## 4. Follow-on roster (required before Wave-2 dispatch)

A later dated file, written before any Wave-2 packet is sent, must list:

1. The chosen `m = |T_test|` and the justification (which row of the Experiment 34 power table was accepted).
2. The exact task-family IDs in `T_train`, `T_val`, and `T_test`, with grouping maps.
3. The exact solver-configuration pins in `A_train`, `A_val`, and `A_test`.
4. The exact new rater IDs in `H_train`, `H_val`, and `H_test` (IDs only in any public file).
5. A machine-checkable assertion that all nine sets are internally disjoint, disjoint from `DEV_HISTORY_445`, and disjoint from the §1.3 roster.

Until that roster exists, Wave-2 is not open.

**TLDR-end:** [TTJ: prospective T/A/H amendment] The `445`-rating, `50`-task, `175`-artifact snapshot is locked as `DEV_HISTORY_445`. Wave-2 training, validation, and sealed-test pools must be disjoint along grouped tasks, solver configurations, and new rater IDs. Exact new identities are assigned later, before ratings open, and cannot include this opened panel.
