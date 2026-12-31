# Experiment 96 · Offline audit of the Opus harness and Argon label control

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/README.md>

This audit supports trustworthy formal specification coverage judging by checking whether the judge's input and scoring pipeline preserves a supplied control label and records the harness used for each forecast.

As of 12-31-2026, the offline audit and synthetic regression checks are complete. Live attribution and Experiment 39 eligibility remain work in progress (WIP). See the [preregistered audit plan](PREREG.md) and [results.md](results.md).

## Historical evidence

| Check | What the 11-26-2026 receipts show |
| --- | --- |
| Opus harness provenance | **165/175** are tagged Antigravity (`agy_opus`, model `claude-opus-5-5-high`). Exactly items **091–100**, **10/175**, are tagged Claude Code (`claude_opus_cli`, model `claude-opus-5-5` at high effort). All 175 share a request-bundle identifier. |
| Opus overlap | The same integer score appears in **3/3** cross-harness pairs. The absolute expected-score differences are **0.41, 0.00 and 0.09** points. **0/10** fallback items are covered by this overlap. |
| Argon label-in-prompt | Gemini 4 Argon high in Antigravity had **20/20** accepted control responses, of which **4** were label controls on distinct training tasks. Signed Pearson `r = 0.621678` fell below **0.99**. Mean absolute error was **0.6684** points and mean total variation distance was **0.4217**. |
| Argon direction and peer controls | Argon's oracle, blank, vacuous and shuffled means were **4.980, 0.010, 0.010 and 0.025**, respectively, on **4 cases per condition**. Astra in Codex and Opus in Antigravity each recorded label-copy `r = 1.0` and mean absolute error `0` on the same design. |

The Opus export has one row per item. Its three overlap checks are outside the fallback block. The aggregate gives the historical Pearson correlation for the four Argon label controls. Further agreement statistics and sampling intervals would require the per-case data. [Opus export](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results/h4_agy_opus_11-26-2026.jsonl) · [Overlap receipt](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results/repeat_stability_11-26-2026.json) · [Argon aggregate](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results/karpathy_controls_11-26-2026.json) · [Experiment 28 report](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/RESULTS_11-26-2026.md) · [Experiment 33 plan](../33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md).

**Opus.** The historical runner concatenates the same system and user fields for both lanes. It passes the result as a prompt argument to Antigravity and through standard input to Claude Code, where it explicitly disables tools. The common bundle identifier identifies the request file at the caller. Individual submitted prompt bytes and failed attempts are absent from the export. The cause of the fallback and the effect on distributions for these ten files remain unresolved. [Historical runner](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/scripts/run_h4_frontier.py) · [Export code](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/scripts/export_track4_results.py).

**Argon.** The renderer retains the full grading task and asks for realistic uncertainty, then appends a direction to copy a rounded integer and six supplied probabilities verbatim. These instructions can compete, particularly for a concentrated supplied distribution. Experiment 28's amendment attributes the miss to models grading the snippet despite the tag. Correct direction on the four content controls and exact reproduction by Opus in the same harness narrow the failure to the Argon label control. Competing instructions and Argon-specific delivery, formatting, parsing or item pairing remain possible causes. Four-decimal rounding alone changes total variation by at most 0.0003 even after renormalization, far below the recorded 0.4217. [Historical renderer](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/scripts/build_h4_bundle.py) · [Historical amendment](../28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/PREREG.md).

The tracked Experiment 28 results and `plan/` at the pinned source contain the aggregate control receipt and the compact per-artifact forecasts. They lack the exact `requests_h4_controls.jsonl`, raw Argon control replies, per-case scorer output and attempt logs, and Antigravity equivalents for the ten fallback forecasts. The compact forecasts omit raw responses and are for the ordinary grading task. Because `n_ok = 20` covers all five control conditions, parse rejection of the recorded Argon panel is ruled out. The historical parser scans from the first opening brace, accepts trailing text, coerces numbers and tolerates up to 0.05 mass drift, so coercion of accepted replies remains possible. Those are plausible failure surfaces. This audit cannot confirm that any caused the recorded Argon miss.

## Offline verification

From the repository root, use Python 3.10 or later.

```sh
audit_dir=experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026
python3 -B -m unittest discover -s "$audit_dir" -v
python3 -B "$audit_dir/audit.py" receipts
```

**Implementation tests.** 28 tests cover the exact legacy and copy-only prompt bytes, historical request rows whose `user` field already contains the label suffix, the placement of a copy-precedence instruction, score orientation, the difference between a matching distribution and high Pearson correlation, lane misassignment, malformed replies, missing or mismatched captures, and the pinned receipt totals. The prompt, parser and score fixtures use invented cases. The receipt test and the `receipts` command read the dated provenance and summary records from the pinned Git object.

## Replay prerequisite and remaining gate

For a future authorized receipt, the offline diagnostic reads a JSON list from standard input. Each case has `id`, the original `system` string, a `user` string that may be either the three-file grading block or the historical request `user` that already ends with the label suffix, and the exact `target_mean` and six-cell `target_hist` as rendered. Capture the literal submitted prompt and raw returned text in `{"prompt": "...", "response": "..."}` for each arm. Use matching item IDs and record the pinned model, harness, effort and attempts in the caller's provenance record. The diagnostic parser is stricter than the historical parser: it requires one JSON object, integer scores and mass within 0.0003.

- `legacy` reproduces the historical combined prompt with its label suffix.
- `copy_override` adds an explicit precedence instruction to the same grading prompt, keeping the artifact text and label suffix.
- `copy_only` supplies just the label and a request to echo it.

The diagnostic checks exact prompt text before parsing. It reports label reproduction, parse failures, missing captures or prompt differences for each case. Signed Pearson uses expected scores on a complete panel with variation. Integer agreement and total variation are tracked separately. A legacy failure followed by an override success on the same cases would support instruction competition. Success only in the copy-only arm would leave the grading context, placement and input length as possible explanations.

```sh
python3 -B experiments/96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/audit.py replay < authorized-control-captures.json
```

**Experiment 39 remains closed.** The frozen plan still requires harmonized Opus evidence for items 091–100 through the pinned Antigravity harness and a qualifying Argon label control at Pearson `r ≥ 0.99`, along with the existing workload sign-off. Any changed H4 features are subject to the existing re-pin requirement before collection. The new diagnostic arms and synthetic tests confer no eligibility. [Experiment 39 status](../39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/README.md) · [Experiment 39 recorded requirements](../39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/results.md).
