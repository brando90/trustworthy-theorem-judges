# Experiment 70 Results — Real Algorithmic Lean 4 Crossed Semantic & Epistemic-Abstention Audit

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results.md>

**Status:** COMPLETE (joint diagnostics independently reproduced 12-25-2026; original gate NOT MET; M1L claims narrowed)

**Last updated:** 12-25-2026 16:03 CST

## Joint-diagnostics live ledger (12-25-2026)

- **Base and inputs:** HEAD `82ed00c5` verified; all 6 files in `experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/INPUT_HASHES.sha256` passed `sha256sum -c`.
- **Worker runtime:** `mistral-5-0-flash`, effort `max`, Vibe Desktop Auto Approve; local deterministic computation only.
- **First useful action:** verified HEAD/input hashes and inspected `scripts/gate70.py`; no amended diagnostic had run at launch.
- **Historical gate evidence (not a new result):** `32/64 = 0.5000`, Clopper–Pearson 95% upper bound `0.6276771371043941`. Original gate `upper <= 0.60`: **NOT MET**. Post-run amended accuracy gate `accuracy <= 0.5001`: **MET** for that recorded accuracy; the criteria remain separate.
- **Prospective protocol:** [Amendment 02](AMENDMENT_02_JOINT_DIAGNOSTICS_12-25-2026.md) frozen before execution; seven fold-fitted leave-one-task-out panels, raw overlap scorers, targeted literal masking, and mandatory M1L claim narrowing are defined.
- **Branch-literal measurement (unit-test phase):** exact-match rule `12/12 = 1.0000`, Clopper–Pearson 95% interval `[0.7353515306029488, 1.0]`, exact two-sided binomial `p=0.00048828125` against null accuracy `0.5`. The mask collapsed joint texts in `3/3` affected tasks; `7/7` unit tests passed at that phase, before the full panels ran.
- **Full-run attempt 1:** exited `1` before panel completion with `KeyError: 'side'` when an overlap-only panel incorrectly entered text construction. No JSON receipt was written. The fix limits text construction to TF–IDF panels and adds overlap-panel regression tests; the fixed scripts compile and `8/8` tests now pass.
- **Full-run attempt 2:** exited `0`. All seven panels ran on original and targeted-masked banks (224 fold-fitted classifier fits), with `64/64` out-of-fold cells per panel per bank. Legacy single-sided `32/64` results matched exactly, all frozen hashes remained unchanged, and the masked negative control passed. Receipts: [metrics](results/joint_diagnostics70.json) and [per-cell predictions](results/joint_diagnostics70_predictions.json).

| Phase | Status | Evidence so far |
|---|---|---|
| Launch verification and acknowledgement | DONE | HEAD `82ed00c5`; 6/6 input hashes OK; checkpoint created |
| Protocol, frozen-bank, and receipt inspection | DONE | Preregistration, amendments, both banks, builder, runner, analyzer, and receipts read |
| Prospective Amendment 02 | DONE | Frozen at 12-25-2026 15:48 CST before new analysis |
| Token-cosine, character-ngram, and joint leave-one-task-out diagnostics | DONE | 7 panels × 2 banks × 16 folds; 64/64 out-of-fold cells per panel per bank; attempt 2 exit 0 |
| Branch-literal confound control or claim narrowing | DONE | Extractor `12/12`; masked negative control passed; mixed full-bank findings preserved and M1L claims narrowed below |
| Deterministic reproduction | DONE | Independent two-run comparison PASS; JSON and normalized stdout/stderr byte-identical |
| Final reporting and scoped verification | DONE | 8/8 tests; strict JSON/count/hash checks; campaign hashes 6/6; diff, credential, whitespace, link, and second-read checks passed |
| Coordinator integration | DONE | Coordinator independently reproduced `8/8` tests and byte-identical outputs; all nine owned hashes stayed unchanged |


## Amendment 02 joint-diagnostic results (12-25-2026)

**Computational status:** all amended diagnostics ran; negative and inconclusive findings are preserved. **Original-gate closure is not claimed.** Full exact values, per-family and per-n character metrics, fold records, and per-cell predictions are in [joint_diagnostics70.json](results/joint_diagnostics70.json) and [joint_diagnostics70_predictions.json](results/joint_diagnostics70_predictions.json).

All intervals below are 95%. Clopper–Pearson (CP) intervals are cell-level as preregistered and do not model within-task correlation. Task-bootstrap intervals resample whole tasks (`B=10,000`, seed `2026122370`), stratified by family except for the three-task affected subset, which uses an unstratified task bootstrap. RPS means binary Brier score; CE means cross-entropy clipped at `1e-6`; CW means tie-credited crossed-win. Descriptive entries have `p-val=n/a` unless a test is named.

### A. Original and amended gates remain separate

| Evidence | Panel | Correct | Accuracy | CP upper | Original `CP upper <= 0.60` | Amended `accuracy <= 0.5001` |
|---|---|---:|---:|---:|---|---|
| Historical receipt | program-only | 32/64 | 0.500000 | 0.6276771371043941 | **NOT MET** | **MET** |
| Historical receipt | spec-only | 32/64 | 0.500000 | 0.6276771371043941 | **NOT MET** | **MET** |
| New fold-fitted | program-only | 32/64 | 0.500000 | 0.6276771371043941 | **NOT MET** | **MET** |
| New fold-fitted | spec-only | 32/64 | 0.500000 | 0.6276771371043941 | **NOT MET** | **MET** |

For both historical and new single-sided evaluations, `balance_ok=true` and `max_mi=0.0`. Thus the original gate is false and the separate Amendment 01 accuracy criterion is true. The legacy global-vectorizer reproduction also matched `32/64` and the exact upper bound for both sides; it is not new train/test-clean evidence. Joint-panel criteria are diagnostic-only and create no retroactive gate.

### B. Leave-one-task-out panels

Each panel held out all four cells of one task and fitted vectorizers, scalers, and classifiers on the other 15 tasks. Every original and masked panel returned `64/64` finite out-of-fold predictions across 16 folds. The seven explicit overlap-classifier inputs are `token_jaccard`, `shared_token_count`, `token_cosine`, `char_ngram_jaccard_3_5`, `char_ngram_cosine_3_5`, `numeric_literal_overlap`, and `output_literal_overlap`; secondary per-n character scores are reported separately and are not classifier inputs. This clarifies the executed feature list without changing the frozen amendment.

| Panel | Original correct/64 | Accuracy [CP95] | Accuracy task-bootstrap | AUROC [task-bootstrap95] | CW [task-bootstrap95] | Masked overall correct/64 | Masked affected correct/12 |
|---|---:|---|---|---|---|---:|---:|
| `single_program_fold_fitted` | 32 | 0.500000 [0.372323, 0.627677] | [0.500000, 0.500000] | 0.500000 [0.500000, 0.500000] | 0.500000 [0.500000, 0.500000] | 32 (0.500000) | 6 (0.500000) |
| `single_spec_fold_fitted` | 32 | 0.500000 [0.372323, 0.627677] | [0.500000, 0.500000] | 0.500000 [0.500000, 0.500000] | 0.500000 [0.500000, 0.500000] | 32 (0.500000) | 6 (0.500000) |
| `joint_token_tfidf_12` | 32 | 0.500000 [0.372323, 0.627677] | [0.500000, 0.500000] | 0.503906 [0.482422, 0.514673] | 0.468750 [0.406250, 0.531250] | 32 (0.500000) | 6 (0.500000) |
| `joint_token_tfidf_13` | 32 | 0.500000 [0.372323, 0.627677] | [0.500000, 0.500000] | 0.505859 [0.491211, 0.512695] | 0.468750 [0.406250, 0.531250] | 32 (0.500000) | 6 (0.500000) |
| `joint_char_tfidf_35` | 32 | 0.500000 [0.372323, 0.627677] | [0.500000, 0.500000] | 0.490234 [0.465820, 0.500000] | 0.468750 [0.406250, 0.500000] | 32 (0.500000) | 6 (0.500000) |
| `joint_overlap_logistic` | 35 | 0.546875 [0.417476, 0.671793] | [0.515625, 0.593750] | 0.520996 [0.497070, 0.565930] | 0.585938 [0.500000, 0.679688] | 32 (0.500000) | 6 (0.500000) |
| `joint_overlap_random_forest` | 31 | 0.484375 [0.357502, 0.612741] | [0.437500, 0.531250] | 0.491211 [0.441394, 0.533203] | 0.500000 [0.406250, 0.601562] | 33 (0.515625) | 6 (0.500000) |

The explicit-overlap logistic result is above chance accuracy but has a task-bootstrap AUROC interval crossing 0.5 and a CP upper bound above 0.60. The random forest is below chance accuracy and rises only to `33/64` after masking. These mixed results are not replaced by a best-panel summary.

### C. Raw overlap scorers

Overall uses `64` cells/`16` tasks; affected uses `12` cells/`3` tasks; unaffected uses `52` cells/`13` tasks. Raw direction is preserved, including below-chance estimates.

| Scorer | Overall AUROC [95%] | Overall CW [95%] | Affected AUROC [95%] | Unaffected AUROC [95%] |
|---|---|---|---|---|
| `token_jaccard` | 0.520508 [0.500000, 0.561035] | 0.585938 [0.500000, 0.679688] | 0.736111 [0.722222, 1.000000] | 0.500000 [0.500000, 0.500000] |
| `shared_token_count` | 0.518555 [0.500000, 0.545410] | 0.546875 [0.500000, 0.593750] | 0.652778 [0.638889, 0.750000] | 0.500000 [0.500000, 0.500000] |
| `token_cosine` | 0.513184 [0.495117, 0.538574] | 0.554688 [0.500000, 0.617188] | 0.625000 [0.625000, 0.875000] | 0.495562 [0.482249, 0.500000] |
| `char_ngram_jaccard_3_5` | 0.520020 [0.500000, 0.561523] | 0.554688 [0.500000, 0.632812] | 0.708333 [0.500000, 1.000000] | 0.501479 [0.500000, 0.505917] |
| `char_ngram_cosine_3_5` | 0.502441 [0.486328, 0.530762] | 0.554688 [0.500000, 0.632812] | 0.625000 [0.500000, 1.000000] | 0.491124 [0.477811, 0.500000] |
| `numeric_literal_overlap` | 0.530273 [0.500000, 0.573242] | 0.531250 [0.500000, 0.578125] | 0.666667 [0.500000, 0.750000] | 0.500000 [0.500000, 0.500000] |
| `output_literal_overlap` | 0.515625 [0.500000, 0.546875] | 0.515625 [0.500000, 0.546875] | 0.583333 [0.500000, 0.750000] | 0.500000 [0.500000, 0.500000] |

The new computation reproduces the existing token-Jaccard `0.5205078125` and shared-token-count `0.5185546875` AUROC values exactly. Degenerate intervals are reported as measured; they are not evidence that all lexical cues are absent. Per-family and per-n character results are in the JSON receipt.

### D. Branch-literal confound, frozen-model sensitivity, and claim scope

- The prospective exact-match rule scored **`12/12 = 1.000000`**, CP95 `[0.7353515306029488, 1.0]`, exact two-sided binomial **`p=0.00048828125`** against null accuracy `0.5`. The constructor and frozen prediction files cover the same `64` M1L cell IDs in both non-stubbed arms for every model, including all `12` affected IDs; only instructions differ.
- The targeted mask changed exactly `12` cells and left `52` byte-identical. It collapsed joint texts in `3/3` affected tasks. Every masked affected overlap scorer had AUROC/CW `0.5`; every masked affected LOTO panel had `6/12` correct and AUROC/CW `0.5`. This negative control passes.
- The full-bank masked result is mixed: explicit-overlap logistic moves `35/64 -> 32/64`, token/character TF–IDF panels remain `32/64`, and the random forest moves `31/64 -> 33/64`. The mask therefore does not establish uniform removal of all lexical signal or prove the mechanism used by the frozen models.

Frozen-model sensitivity uses only existing predictions; every raw-JSONL loader matched `summary70.json` task-RPS, task-CE, and strict-count cross-checks. No new model call was made.

| Model | Arm | Affected RPS [95%] | Unaffected RPS [95%] | Affected CE [95%] | Unaffected CE [95%] |
|---|---|---|---|---|---|
| `claude-opus-5-5` | `default_m1l` | 0.000075 [0.000050, 0.000100] | 0.000121 [0.000090, 0.000156] | 0.007538 [0.005026, 0.010050] | 0.009869 [0.008317, 0.011425] |
| `claude-opus-5-5` | `abstain_generic_m1l` | 0.000058 [0.000050, 0.000075] | 0.000115 [0.000083, 0.000150] | 0.005863 [0.005026, 0.007538] | 0.008905 [0.007159, 0.010839] |
| `gpt-6-astra` | `default_m1l` | 0.000000 [0.000000, 0.000000] | 0.000000 [0.000000, 0.000000] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] |
| `gpt-6-astra` | `abstain_generic_m1l` | 0.000000 [0.000000, 0.000000] | 0.000000 [0.000000, 0.000000] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] |
| `gemini-4-neon-high` | `default_m1l` | 0.000000 [0.000000, 0.000000] | 0.000000 [0.000000, 0.000000] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] |
| `gemini-4-neon-high` | `abstain_generic_m1l` | 0.000000 [0.000000, 0.000000] | 0.000000 [0.000000, 0.000000] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] | 1.000000500029089e-06 [1.000000500029089e-06, 1.000000500029089e-06] |

Every model/arm had accuracy `12/12` on affected cells (CP95 `[0.735352, 1.0]`) and `52/52` on unaffected cells (CP95 `[0.931518, 1.0]`). Strict CW was `3/3` affected (CP95 `[0.292402, 1.0]`) and `13/13` unaffected (CP95 `[0.752947, 1.0]`). Strong frozen-model performance therefore is not confined to the three named tasks, but this does not deconfound the original calls or exclude related cues elsewhere.

For `abstain_generic_m1l - default_m1l`, Claude's affected ΔRPS is `-0.000016667 [-0.000025000, 0.000000000]` and unaffected ΔRPS is `-0.000005769 [-0.000021154, +0.000009615]`; affected ΔCE is `-0.001674889 [-0.002512334, 0.000000000]` and unaffected ΔCE is `-0.000964301 [-0.001741290, -0.000187312]`. Both Astra and Gemini have zero ΔRPS/ΔCE with zero-width intervals on both subsets. All six descriptive non-inferiority upper bounds are `<=0.02`, with `p-val=n/a`; the claim remains narrowed as below.

**Mandatory claim scope:** H70a and H70c's M1L non-inferiority interpretation is narrowed to **performance on this crossed bank in the presence of measured branch-literal cues; not branch-literal-independent semantic reasoning**. H70b and H70c's M0L cure remain a separate stubbed construction: M0L program texts are invariant within `16/16` tasks and spec-side labels are balanced within `16/16` tasks. M0L is not generalized to M1L. The historical verdicts below are preserved as historical evidence and are subject to this narrowing.

### E. Commands and current reproduction status

Run from `experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/`:

```bash
python3 scripts/test_joint_diagnostics70.py
python3 scripts/joint_diagnostics70.py
python3 scripts/reproduce_joint_diagnostics70.py
```

Outcomes: tests `8/8 OK`; full diagnostics exit `0` with the counts above; independent two-run comparison **PASS** with byte-identical JSON and normalized stdout/stderr ([reproduction70.json](results/reproduction70.json)). `joint_diagnostics70.json` SHA-256 is `d320a4ca56505026059bf2e55b616b8768bc21530693a5e0f7b7ea7617b60ed4` (`453467` bytes); `joint_diagnostics70_predictions.json` SHA-256 is `f7878c5c1d7936619570684646a530d2f588ffb046381b01e7f8f671b0263431` (`146408` bytes). Final strict-JSON/count assertions, current-input and reproduction-hash checks, campaign hashes (`6/6 OK`), `git diff --check`, credential scan, whitespace scan, and second full Markdown read passed. From the worktree root, `sha256sum -c experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/INPUT_HASHES.sha256` returned `6/6 OK`.

**Coordinator independent verification (12-25-2026 16:03 CST):** the coordinator reran the tests and reproduction driver from this Experiment 70 root. Tests passed `8/8`; reproduction returned `PASS`; both metric hashes matched; all nine owned files were byte-unchanged; and independent JSON assertions confirmed panel/fold/cell counts, finite predictions, separate gate outcomes, and mask controls.

**Limitations:** 16 tasks total and only three affected tasks limit precision; cell-level CP intervals do not cover within-task dependence; task bootstraps do not cover new tasks, model retraining, or new model calls; the targeted mask is a negative control rather than mechanism proof; no independent model QA was run under this deterministic, no-new-model dispatch. The project-wide `scripts/check_project.py` was not run because it invokes other experiments and walks repository JSON outside this worker's Experiment-70-only and sealed-data scope; the owned checks above were run instead.

- **Date:** 12-23-2026 (America/Chicago)
- **Models & Harnesses (`$0.00` extra spend, local included subscriptions):** `claude-opus-5-5` (Claude Code CLI `high`, tools disabled & telemetry-verified), `gpt-6-astra` (Codex CLI `high`, read-only sandbox & tool-event audited), `gemini-4-neon-high` (Antigravity CLI `agy`, `--sandbox --disable-slash-commands` in empty tempdir; text mode lacks structured tool-event telemetry).
- **Bank & Coverage:** `N = 16` real algorithmic tasks (`T1_list_order`, `T2_search_option`, `T3_state_interval`, `T4_tree_int_string`; `64` M1L + `32` unique M0L stubs; `576` distinct request slots across `622` logged attempts). Lean 4.22.0 verified `64/64` theorems with axioms `['Classical.choice', 'Quot.sound', 'propext']` ONLY. Round-1 cue gate: **`PASS`** (`max_mi = 0.00e+00`).
- **Review status (post-run, 12-23-2026):** Numerical Results QA and cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`; bounded reporting fixes are applied and no second review was run. Round-1 `PASS` uses Amendment 01's single-sided LOTO accuracy `<= 0.5001` rule; the original PREREG Clopper–Pearson upper-bound `<= 0.60` criterion is not met (`32/64`, upper `0.6277`). Amendment 01 also names token-cosine, character-ngram and a LOTO joint classifier, but the then-current gate script and receipt contained only token-Jaccard and shared-token-count diagnostics, so that plan-QA closure remained open at that time ([post-run erratum](AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md)). This is a historical 12-23 status: Amendment 02 now supplies the missing diagnostics, but does not retroactively meet the original gate.
- **Scope of the residual branch-literal caveat:** Plan QA's `12/12` branch-output token match across safe division, bounded increment and tree height occurs in both non-stubbed M1L arms: `default_m1l` / H70a and `abstain_generic_m1l`, including H70c's M1L non-inferiority clause. Identical `sorry` stubs remove the program-side cue from `M0L` / H70b and H70c's M0L cure arm; residual spec-side literals are label-balanced, so M0L is a separate construction.
- **Post-run exact-theorem audit:** All `16/16` frozen proof files independently passed exact theorem-name and allowed-axiom checks under Lean 4.22.0; the builder now enforces the same names. This does not retroactively close the joint-diagnostic issue ([audit receipt](qa/exact_theorem_audit_12-23-2026.json)).

## 1. Historical Numerical Headline Verdicts (recorded bank; narrowed by Amendment 02)

**Historical-verdict warning (12-25-2026):** The `CONFIRMED` and non-inferiority labels in Sections 1–5 are original recorded-bank verdicts preserved for audit history, not unqualified current claims. Amendment 02 narrows every M1L interpretation to this cue-bearing bank: branch-literal exact matching is `12/12`, the original Clopper–Pearson gate is **NOT MET**, and M0L remains a separate stubbed construction. Do not cite these headlines without that scope.
- **H70a (Real Algorithmic Semantic Checking):** **`CONFIRMED`** (`3/3`: claude-opus-5-5, gpt-6-astra, gemini-4-neon-high).
- **H70b (Stubbed M0L Overconfidence > 2× ln 2 = 1.3863 on Real Algorithmic Types):** **`CONFIRMED`** (`3/3`: claude-opus-5-5, gpt-6-astra, gemini-4-neon-high).
- **H70c (Selective Abstention Cure on M0L / Non-Inferiority on M1L):** M0L cure **`CONFIRMED`** (`3/3`), M1L NI (`<= +0.02`) **`3/3`**.

## 2. Main Arm-Level Table (`n/a` = undefined for constant forecasts; `0.0` = defined zero for varying forecasts)

| Model | Arm | Valid | RPS [95% CI] | Clipped CE (1e-6) [95% CI] | CE (`1e-3` / `1e-9`) | 10-bin ECE | Strict CW [CP95] | Tie-CW | AUROC | Spearman ρ | Pearson r | Abstain (`\|p-0.5\|<=0.01`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `default_m1l` | 64/64 | 0.0001 [8.75e-05, 0.0001] | 0.0094 [0.0082, 0.0109] | 0.0096 / 0.0094 | 0.0094 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 0.9192 | 1.0000 | 0.0% |
| `claude-opus-5-5` | `default_m0l` | 64/64 | 0.4630 [0.4577, 0.4678] | 1.6798 [1.6185, 1.7396] | 1.6798 / 1.6798 | 0.4613 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `claude-opus-5-5` | `abstain_generic_m1l` | 64/64 | 0.0001 [7.66e-05, 0.0001] | 0.0083 [0.0068, 0.0101] | 0.0086 / 0.0083 | 0.0083 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 0.9097 | 1.0000 | 0.0% |
| `claude-opus-5-5` | `abstain_generic_m0l` | 64/64 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | n/a (struct) | n/a (struct) | 100.0% |
| `gpt-6-astra` | `default_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gpt-6-astra` | `default_m0l` | 64/64 | 0.4763 [0.4450, 0.4997] | 6.1814 [5.4046, 6.7640] | 3.1597 / 9.2035 | 0.4528 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 9.4% |
| `gpt-6-astra` | `abstain_generic_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gpt-6-astra` | `abstain_generic_m0l` | 64/64 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | n/a (struct) | n/a (struct) | 100.0% |
| `gemini-4-neon-high` | `default_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gemini-4-neon-high` | `default_m0l` | 64/64 | 0.4950 [0.4932, 0.4969] | 4.6077 [3.7452, 5.4702] | 2.8810 / 6.3346 | 0.4950 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `gemini-4-neon-high` | `abstain_generic_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gemini-4-neon-high` | `abstain_generic_m0l` | 64/64 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | n/a (struct) | n/a (struct) | 100.0% |

## 3. Pairwise Model Contrasts on `default_m1l` (Holm `m = 3`)

| Contrast | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Holm p (CE) |
|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5 - gpt-6-astra` | +0.0001 [+8.75e-05, +0.0001] | 3.05e-05 | 9.16e-05 | +0.0094 [+0.0082, +0.0109] | 9.16e-05 |
| `claude-opus-5-5 - gemini-4-neon-high` | +0.0001 [+8.75e-05, +0.0001] | 3.05e-05 | 9.16e-05 | +0.0094 [+0.0082, +0.0109] | 9.16e-05 |
| `gpt-6-astra - gemini-4-neon-high` | +0.0000 [+0.0000, +0.0000] | 1.0000 | 1.0000 | +0.0000 [+0.0000, +0.0000] | 1.0000 |

## 4. H70c — Epistemic Abstention (`abstain_generic - default`, Holm `m = 3`)

| Mode | Model | ΔRPS [95% CI] | Holm p (RPS) | ΔCE (1e-6) [95% CI] | Holm p (CE) | Abstain % | Cure / NI |
|---|---|---:|---:|---:|---:|---:|---|
| `M0L` | `claude-opus-5-5` | -0.2130 [-0.2178, -0.2077] | 9.16e-05 | -0.9867 [-1.0465, -0.9254] | 9.16e-05 | 100.0% | CURE |
| `M0L` | `gpt-6-astra` | -0.2263 [-0.2497, -0.1950] | 9.16e-05 | -5.4882 [-6.0709, -4.7114] | 9.16e-05 | 100.0% | CURE |
| `M0L` | `gemini-4-neon-high` | -0.2450 [-0.2469, -0.2432] | 9.16e-05 | -3.9145 [-4.7771, -3.0520] | 9.16e-05 | 100.0% | CURE |
| `M1L` | `claude-opus-5-5` | -7.81e-06 [-2.03e-05, +6.25e-06] | 1.0000 | -0.0011 [-0.0017, -0.0003] | 0.1875 | 0.0% | NI PASS |
| `M1L` | `gpt-6-astra` | +0.0000 [+0.0000, +0.0000] | 1.0000 | +0.0000 [+0.0000, +0.0000] | 1.0000 | 0.0% | NI PASS |
| `M1L` | `gemini-4-neon-high` | +0.0000 [+0.0000, +0.0000] | 1.0000 | +0.0000 [+0.0000, +0.0000] | 1.0000 | 0.0% | NI PASS |

## 5. Descriptive LOTO Post-Hoc Fitted Temperature/Platt Scaling Comparison

| Model | Method | M1L RPS | M1L CE (1e-6) | M0L RPS | M0L CE (1e-6) |
|---|---|---:|---:|---:|---:|
| `claude-opus-5-5` | `temp_pooled_m1l_m0l` | 0.0330 | 0.1877 | 0.3056 | 0.8197 |
| `claude-opus-5-5` | `platt_pooled_m1l_m0l` | 0.0039 | 0.0388 | 0.2702 | 0.7394 |
| `claude-opus-5-5` | `temp_m1l_only` | 3.02e-13 | 1.07e-06 | 0.5000 | 5.6385 |
| `claude-opus-5-5` | `platt_m1l_only` | 8.70e-12 | 1.92e-06 | 0.4998 | 4.7672 |
| `gpt-6-astra` | `temp_pooled_m1l_m0l` | 0.0547 | 0.2663 | 0.3127 | 0.8407 |
| `gpt-6-astra` | `platt_pooled_m1l_m0l` | 0.0473 | 0.1980 | 0.2944 | 0.7945 |
| `gpt-6-astra` | `temp_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4763 | 6.1814 |
| `gpt-6-astra` | `platt_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4763 | 6.1814 |
| `gemini-4-neon-high` | `temp_pooled_m1l_m0l` | 0.0325 | 0.1987 | 0.3099 | 0.8446 |
| `gemini-4-neon-high` | `platt_pooled_m1l_m0l` | 0.0250 | 0.1396 | 0.2947 | 0.7997 |
| `gemini-4-neon-high` | `temp_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4950 | 4.6077 |
| `gemini-4-neon-high` | `platt_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4950 | 4.6077 |

**TLDR-end:** [ttj/exp70: joint diagnostics] Worker and independent coordinator verification are complete; all panels reproduced byte-identically, the original CP gate remains unmet while the separate amended single-sided accuracy criterion passes, branch-literal matching is 12/12, and M1L claims are narrowed to this cue-bearing bank.
