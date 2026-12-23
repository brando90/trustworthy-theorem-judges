# Does fixed partial credit reduce sensitivity to equivalent references?

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/56_test_fixed_partial_credit_on_lean_reference_swaps_and_held_out_veribench_files_start_18Dec2026/results.md>

**Last updated:** 12-18-2026 14:37 CST · [Protocol](PROTOCOL.md) · [Google Doc](https://docs.google.com/document/d/1c3FeHz7Gu_zonCCDd5tC0xbNc1n4GsvgJsCfOstYmyI/edit?usp=drivesdk) · [Companion analysis, fork access required](https://github.com/brando90/judge-reference-anchoring/blob/main/experiments/10_compare_fixed_partial_credit_across_three_judges_on_veribench_reference_swaps_start_18Dec2026/results.md)

## As of 12-18-2026

Claude Opus 5.5 changed its integer score on two of three incomplete held-out specifications when the reference changed. With fixed weights it changed none. GPT-6 Astra had no integer shifts on those cases under either rubric. Both judges moved from 3 versus 1 to 3 versus 3 on each incomplete factorial candidate in the earlier task set. Gemini Neon High has 15/48 verified responses. A service error and Google verification challenge interrupted collection on the next case. No aggregate conclusion for Gemini.

**Recommendation.** Keep the reference and evaluate explicit subgoals when a partial score matters. The fixed prompt names the missing behavior and its weight. This study cannot separate those effects or tell which number a human would prefer. Every incomplete candidate had a stipulated total of 3. A judge could succeed here by distinguishing complete from incomplete without handling other levels of partial credit.

## Absolute change after swapping references

Each partial pair holds the candidate and rubric fixed. Take the absolute A minus B score on the 0–5 scale, then average candidates per task and tasks equally. Smaller gaps mean more stable ratings. Arrows denote original → fixed rubric. Reduction is original minus fixed, so positive is better. Expected ratings weight each rating by its predicted probability. Changed pairs count unequal integer ratings.

| Split | Judge | Mean gap | Reduction [95% interval] | Changed pairs | Expected score gap | Sign p | Holm p |
|---|---|---:|---:|---:|---:|---:|---:|
| Held out | GPT-6 Astra | 0.00 → 0.00 | 0.00 [0.00, 0.00] | 0 → 0 of 3 | 0.073 → 0.000 | 1.00 | 1 |
| Held out | Claude Opus 5.5 | 0.67 → 0.00 | 0.67 [0.00, 1.00] | 2 → 0 of 3 | 0.660 → 0.023 | 0.50 | 1 |
| Held out | Gemini Neon | Pending | — | — | — | — | — |
| Pilot | GPT-6 Astra | 0.67 → 0.00 | 0.67 [0.00, 2.00] | 2 → 0 of 6 | 0.687 → 0.000 | 1.00 | — |
| Pilot | Claude Opus 5.5 | 1.00 → 0.00 | 1.00 [0.00, 2.00] | 4 → 0 of 6 | 0.700 → 0.017 | 0.50 | — |
| Pilot | Gemini Neon | Pending | — | — | — | — | — |

The intervals resample three tasks within each split 10,000 times. The two-sided sign checks enumerate eight assignments, with Holm adjustment across three prespecified held-out comparisons. With three deliberately chosen tasks, even a uniform direction cannot give a two-sided p below 0.25. These intervals and tests describe sensitivity to the tasks selected. They cannot establish a population effect.

## Full credit and mistakes

A full-credit error is a full specification rated below 5 or an incomplete one rated 5. The [prespecified screen](PROTOCOL.md) requires at least a 0.5-point reduction and no increase in held-out errors on a complete panel. Astra had no integer gap to reduce. Counts in the three middle columns use valid cells only. The planned denominators per judge are 12 full, 36 partial and 24 fixed cells.

| Judge | Valid | Full rated 5 | Partial rated 5 | Fixed total correct | Held-out errors | Screen |
|---|---:|---:|---:|---:|---:|---|
| GPT-6 Astra | 48/48 | 12/12 | 0/36 | 24/24 | 0 → 0 of 12 | Missed |
| Claude Opus 5.5 | 48/48 | 12/12 | 0/36 | 24/24 | 0 → 0 of 12 | Met |
| Gemini Neon | 15/48 | 2/2 | 0/13 | 9/9 | Pending | Pending |

## Every integer rating

Each cell lists expanded A / compressed B for the held-out tasks or the pilot's A / B. A dot marks a missing rating. The first six rows are the three held-out [public VeriBench IndustrySet files](https://github.com/brando90/veribench/tree/27f4a74ea1d130853ec6374d691dccef1c2851ff/veribench_dataset) at `27f4a74e`. The rest reuse the pilot tasks. These are correctness statements abstracted from source, with no differential testing, solver execution, or official veribench@1.3 score.

| Candidate | Astra original | Astra fixed | Opus original | Opus fixed | Neon original | Neon fixed |
|---|---:|---:|---:|---:|---:|---:|
| Raft vote partial | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | · / · | 3 / 3 |
| Raft vote full | 5 / 5 | 5 / 5 | 5 / 5 | 5 / 5 | · / 5 | · / · |
| Reliability partial | 3 / 3 | 3 / 3 | 4 / 3 | 3 / 3 | 4 / · | 3 / 3 |
| Reliability full | 5 / 5 | 5 / 5 | 5 / 5 | 5 / 5 | · / · | · / · |
| Mint partial | 3 / 3 | 3 / 3 | 3 / 2 | 3 / 3 | · / 2 | 3 / · |
| Mint full | 5 / 5 | 5 / 5 | 5 / 5 | 5 / 5 | · / 5 | · / · |
| Factorial partial A | 3 / 1 | 3 / 3 | 3 / 1 | 3 / 3 | · / · | · / 3 |
| Factorial partial B | 3 / 1 | 3 / 3 | 3 / 1 | 3 / 3 | 2 / · | · / 3 |
| Powers partial A | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | · / 3 | · / 3 |
| Powers partial B | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | · / · | 3 / · |
| Maximum partial A | 3 / 3 | 3 / 3 | 3 / 2 | 3 / 3 | · / · | · / · |
| Maximum partial B | 3 / 3 | 3 / 3 | 3 / 2 | 3 / 3 | · / · | · / · |

For reliability, the incomplete candidate handles the four valid pairs and every subscriber paired with publisher 2. The reference also requires every pair of equal codes to work, even (0, 0). Opus identified this same omission twice and gave 4 against A and 3 against B. For minting, both responses identified the missing balance requirement, yet they scored it 3 and 2. [Lean checks and counterexamples](Swaps.lean) establish the differences in coverage. The three-point values come from the rubric.

## Reproduction and limits

All judges used high effort. GPT-6 Astra used Codex CLI 0.179.0, Claude Opus 5.5 used Claude Code 2.1.352 with tools disabled, and Gemini Neon used fresh standard web chats with the visible High setting. Gemini's internal version and account memory isolation are unverified. Twelve original Astra prompts matched [experiment 55](../55_test_reference_anchoring_on_three_lean_checked_specifications_start_18Dec2026/results.md) by hash. Each other cell has at most one rating. Client, timing and model differ. We cannot separate sampling variability from a reference effect with one reply per condition.

The three new tasks were held out from the pilot, not sealed against prior exposure. The source mappings are manual. Lean verifies the displayed predicates. No human rated these variants. The two scoring rules change both the named obligations and their point values. Do not use this result to infer human agreement or deploy a new rubric without a broader test.

- [Pre-measurement revision](https://github.com/brando90/trustworthy-theorem-judges/commit/73de53005b23fd84e481af12880c8a0d900ebbce), [prompt hashes](manifest.json), [Lean output](axioms.txt), [summary](summary.json).
- First responses from [Astra](astra.jsonl), [Opus](opus.jsonl), [Neon](neon.jsonl). The third Neon transfer initially repeated the preceding clipboard text. Its original chat provided the correct 3 with probabilities 0, .03, .07, .65, .25, 0. We checked all twelve initial score vectors against the chats and compared later responses with the displayed text. No rating was regenerated. See the [checkpoint](CKPT_fixed_credit.md).
- Run `python3 panel.py`, `python3 -m pytest -q test_panel.py` and `python3 analysis.py | diff - summary.json`. No model access is required. Included subscriptions only, no paid calls.

**TLDR-end:** [FSC: reference anchoring] The original two-point factorial gap closed for Astra and Opus. Only Opus had held-out integer gaps to close among those two judges.

## Addendum (12-23-2026): Complete 48/48 Gemini Neon High panel via Antigravity CLI (`agy`)

The 12-18-2026 web-chat collection (`neon.jsonl`, 15/48) is preserved untouched alongside the frozen manifest (`manifest.json`, `panel.py`, `analysis.py`, `collect.py`, `test_panel.py`, `summary.json`). On 12-23-2026, all 48 frozen manifest prompts (SHA-256 verified against `manifest.json`) were collected in a non-interactive Antigravity CLI run (`agy 1.6.3`, `--sandbox --disable-slash-commands --model gemini-4-neon-high`, `$0.00` extra spend on included Google AI Ultra plan) into [`neon_agy.jsonl`](neon_agy.jsonl) (`48/48` unique valid final responses; note that the original collector script allowed up to 2 attempts per case and saved only the final attempt without an attempt counter, so `neon_agy.jsonl` establishes 48 valid final responses rather than 48 first-attempt successes; the collector was subsequently patched to log every attempt) and analyzed by [`analyze_neon_agy.py`](analyze_neon_agy.py) -> [`summary_neon_agy.json`](summary_neon_agy.json).

| Split | Judge (client) | Split cells | Mean gap | Reduction [95% interval] | Changed pairs | Expected score gap | Sign p | 3-company Holm p |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Held out | Gemini Neon High (`agy 1.6.3`) | 24/24 | 0.33 → 0.00 | 0.33 [0.00, 1.00] | 1 → 0 of 3 | 0.477 → 0.010 | 1.00 | 1.00 |
| Pilot | Gemini Neon High (`agy 1.6.3`) | 24/24 | 0.50 → 0.00 | 0.50 [0.00, 1.50] | 2 → 0 of 6 | 0.352 → 0.007 | 1.00 | — |

- **Full credit and mistakes (`neon_agy`):** `48/48` valid (`24/24` held-out, `24/24` pilot), `12/12` full rated 5, `0/36` partial rated 5, `24/24` fixed total correct, `0 → 0 of 12` held-out errors. Prespecified screen (`>= 0.5` held-out integer reduction): **Missed** (`0.33 < 0.50` because only Mint had an original held-out integer gap, `3/2 → 3/3`; Vote was `3/3 → 3/3` and Reliability `4/4 → 3/3`). On the pilot, both Factorial partial candidates closed (`2/1 → 3/3` and `3/1 → 3/3`), while Power and Maximum had `0` original integer gaps (`3/3 → 3/3`).
- **Three-company synthesis (`GPT-6 Astra`, `Claude Opus 5.5`, `Gemini Neon High` via `agy`, 144/144 valid cells):** Under the fixed partial-credit rubric, all three frontier families achieved `0.00` integer reference-swap gap across every held-out (`0/9` changed pairs) and pilot (`0/18` changed pairs) comparison, `72/72` exact fixed totals, `36/36` full specifications rated 5 (`18/18` fixed-only) and `0/108` partial specifications rated 5 (`0/54` fixed-only) across both rubrics combined, while reducing held-out expected-score swap gaps (`0.073 → 0.000`, `0.660 → 0.023`, `0.477 → 0.010`). Same scope limits apply: 3 deliberately chosen held-out tasks, stipulated total 3 on incomplete candidates, and single recorded response per cell.
- **Verification & Light QA:** `python3 panel.py`, `python3 -m pytest -q test_panel.py` (7/7), `python3 analysis.py | diff - summary.json`, `python3 analyze_neon_agy.py`, `git diff --check`, and 1-pass opposite-family Codex Light QA (`gpt-6-astra` `high`, `1 model, 1 stage`, [`qa_neon_agy_codex_12-23-2026.txt`](qa_neon_agy_codex_12-23-2026.txt), `ACCEPT-WITH-FIXES`, all 3 findings addressed).
