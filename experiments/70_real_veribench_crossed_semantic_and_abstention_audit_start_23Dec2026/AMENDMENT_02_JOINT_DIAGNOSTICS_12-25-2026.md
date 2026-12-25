# Amendment 02 — Experiment 70 Joint Diagnostics and Branch-Literal Confound

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/AMENDMENT_02_JOINT_DIAGNOSTICS_12-25-2026.md>

**Date:** 12-25-2026 (America/Chicago)

**Status:** PROSPECTIVE — frozen before any new diagnostic execution

**Worker runtime:** `mistral-5-0-flash`, effort `max`; local deterministic computation only; no model calls, paid API, new account, sealed data, push, or contact.

## 1. Purpose and preserved evidence

This amendment implements the diagnostics named but not run in Amendment 01 and disclosed in `AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md`. It does not rewrite the original preregistration, Amendment 01, the erratum, frozen banks, frozen predictions, or existing receipts.

Frozen inputs:

| Input | SHA-256 |
|---|---|
| Campaign base | Git `82ed00c5` |
| `results/bank70_m1l.json` | `9f6af6896b852790584723cb9acb5a8d64d45de712aa65d00ee8580daf9df5aa` |
| `results/bank70_m0l.json` | `c749ead6b220344ac6137013d9855ab780a7ef890a121848ed851152effd7130` |
| `results/gate70_round1.json` | `ff53fa1b22fb76bf1c1579cd2e8b5a0b0b75afa6625d2bced67ceefb9654f56e` |
| `results/summary70.json` | `1ef87349c6a6abc714dd9c152bd6d78c3bf037679d45a3adb3f4b53f2994acb1` |
| `scripts/run_judges70.py` | `a6eeae3d16975cd352e18f526bac96ead385e1314540bce5f414104011f67d19` |

The bank has 16 tasks, four crossed cells per task, and 64 M1L cells. Each task has programs A/B and specs S_A/S_B; y=1 on `(A,S_A)` and `(B,S_B)`, and y=0 on the other two cells. M0L is a separate 64-row stubbed construction and is never used to generalize an M1L result.

## 2. Decisive question and measurement contract

**Question:** can program–spec lexical overlap or a text-only joint classifier predict the crossed label, and does the plan-QA branch-literal match explain the affected cells?

| Measurement | Range / chance | Predicted control or literal-compliance result | Decision use |
|---|---|---|---|
| Overlap AUROC and tie-credited crossed-win | `[0,1]` / `0.5` | Constant or within-task-identical masked scores give AUROC `0.5` and crossed-win `0.5` | Descriptive cue measurement; raw direction preserved |
| Leave-one-task-out (LOTO) accuracy | `[0,1]` / `0.5` | A text-only classifier given identical joint texts within a task gets exactly `2/4` correct there | Original and amended criteria reported separately |
| Branch-literal exact-match classifier on the three named tasks | `[0,1]` / `0.5` | Plan QA predicts `12/12`; a lower result triggers extractor review before interpretation | Measures the named confound directly |
| Targeted-mask affected-cell accuracy | `[0,1]` / `0.5` | Expected `6/12`, because masking makes all four joint texts identical within each affected task | Negative control for text-only leakage |
| Frozen-model affected/unaffected RPS, clipped cross-entropy, accuracy, strict crossed-win | RPS/CE `>=0`; accuracy/CW `[0,1]` | No new model result is predicted; the three-task affected subset has wide uncertainty | Sensitivity only; does not deconfound the original model calls |

RPS means binary Brier score. Clipped cross-entropy uses epsilon `1e-6`. Strict crossed-win requires all four within-task inequalities in the direction of the crossed labels. No correlation or calibration claim is made by these diagnostics.

## 3. Fixed feature definitions

### 3.1 Overlap scorers

Compute every scorer from `program_text` and `spec_text` only, on all 64 M1L cells:

1. `token_jaccard`: set Jaccard using the exact `gate70.py` token regex `[A-Za-z0-9_≤≥≠<>:=+\-\[\]\(\)]+`; this must reproduce the existing scorer.
2. `shared_token_count`: size of the same token-set intersection.
3. `token_cosine`: cosine between raw term-frequency vectors from that tokenizer; no IDF and no fitted vocabulary.
4. `char_ngram_jaccard_3_5`: set Jaccard of raw Unicode character 3-, 4-, and 5-grams after whitespace normalization with `' '.join(text.split())`.
5. `char_ngram_cosine_3_5`: cosine between the corresponding character-ngram frequency vectors.
6. Secondary per-n character Jaccard/cosine values for n=3, n=4, and n=5, using the same normalization.
7. `numeric_literal_overlap` and `output_literal_overlap`: intersection counts for numeric literals and for `{true,false,none}`, respectively; these are explicit features in the overlap-classifier panel.

For each scorer report AUROC and tie-credited crossed-win, overall, per family (16 cells/four tasks each), on the 12 affected cells, and on the other 52 cells. Repeat on the targeted-masked bank. Report raw AUROC, not an absolute-value or best-direction replacement.

### 3.2 LOTO panels and train/test separation

Every panel holds out all four cells of one task, fits every vectorizer, scaler, and classifier on the other 15 tasks only, and predicts the held-out four cells. No held-out text contributes to vocabulary, IDF, feature scaling, or fitting. Out-of-fold probabilities use threshold `>=0.5` for accuracy.

The seven prospective panels are:

| Panel | Features and estimator |
|---|---|
| `single_program_fold_fitted` | Program-only TF–IDF, `gate70.py` token pattern, unigrams, logistic regression `C=1`, `max_iter=500`; same as legacy except vectorizer fitting is inside each fold |
| `single_spec_fold_fitted` | Spec-only counterpart of `single_program_fold_fitted` |
| `joint_token_tfidf_12` | `program_text + '\n###SPEC###\n' + spec_text`; TF–IDF token 1–2-grams, logistic regression `max_iter=5000` |
| `joint_token_tfidf_13` | Same joint text; TF–IDF token 1–3-grams, logistic regression `max_iter=5000` |
| `joint_char_tfidf_35` | Same joint text; `analyzer='char_wb'`, character 3–5-grams, `max_features=2000`, logistic regression `max_iter=5000` |
| `joint_overlap_logistic` | Seven explicit overlap features (items 1–7 above), train-fold standardization, logistic regression `max_iter=5000` |
| `joint_overlap_random_forest` | Same seven features; 300 trees, `max_depth=3`, fixed `random_state=2026122370` |

Token TF–IDF panels use the local Experiment 63 token regex `[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∃|∧|∨|≠|==|[^\sA-Za-z_0-9]` and otherwise default `TfidfVectorizer` settings. All random choices are pinned to seed `2026122370`.

Run all seven panels on the original bank and again on the targeted-masked bank: 224 fold-fitted classifier fits total. A separate legacy reproduction may refit the two original single-sided panels with the old global-vectorizer method solely to verify the historical `32/64` receipt; it is not train/test-clean and is not used for new gate evidence.

### 3.3 Uncertainty and denominators

- Every LOTO panel reports `correct/64`, accuracy, exact Clopper–Pearson 95% interval, out-of-fold crossed-win, and a 95% task-cluster bootstrap interval. Missing or non-finite predictions fail the run; no cell is dropped.
- The Clopper–Pearson interval is the protocol's cell-level interval and does not model within-task correlation. The bootstrap resamples whole tasks, never individual cells.
- Bootstrap draws are `B=10,000`, seed `2026122370`, stratified by the four families for the full bank. Per-family intervals resample that family's four tasks. The affected subset has one task in each of three families, so its interval uses an unstratified three-task cluster bootstrap; this limitation is reported rather than hidden by a degenerate stratified interval.
- Overlap AUROC intervals use the same whole-task resampling. Crossed-win intervals resample per-task crossed-win values. Descriptive overlap/model-sensitivity entries use `p-val=n/a` unless a test is explicitly named.

## 4. Gates remain separate

1. **Historical record:** preserve `32/64 = 0.5000` and exact 95% upper bound `0.6276771371043941` for both original single-sided panels.
2. **Original PREREG gate:** Clopper–Pearson 95% upper bound `<=0.60`, with the required balance and mutual-information checks. The historical upper bound fails this gate. New fold-fitted single-sided results are reported alongside, not substituted into, the historical receipt.
3. **Post-run Amendment 01 criterion:** single-sided LOTO accuracy `<=0.5001`, with `balance_ok` and `max_mi <1e-9`. Historical accuracy `0.5000` meets this separate criterion; it is never called an original-gate pass.
4. **New joint panels:** report both numerical criteria for transparency, but label them diagnostic-only. Amendment 02 does not retroactively turn a joint diagnostic into a new preregistered pass/fail gate.
5. No overall Experiment 70 gate-closure claim is allowed while the original criterion is unmet or any required diagnostic is missing.

## 5. Branch-literal confound: fixed extractor and control

### 5.1 Affected scope and arm identity

The affected scope is exactly the three plan-QA tasks and their 12 cells:

- `T2_search_option_04_safe_div`: compare the program `if b == 0 then ... else ...` **then** output with the first spec result for `prog a 0`.
- `T3_state_interval_03_bounded_inc`: compare the program `if x + 1 ≤ cap then ... else ...` **else** output with the spec result for `prog cap cap`.
- `T4_tree_int_string_02_tree_height`: compare the program `.leaf` output with the spec result for `prog (.leaf a)`.

These are the branches whose outputs differ between programs A and B and whose corresponding spec results differ between S_A and S_B. Extract spans from the rendered text with fixed regular expressions; do not use y or cell metadata to choose a span.

Normalize each selected output span to a literal-payload token list using `[A-Za-z_][A-Za-z_0-9']*|\d+`, dropping the constructor `some` and punctuation while retaining numeric literals, identifiers, `none`, `true`, and `false`. Record exact-list equality, set-overlap count, Jaccard, and the exact-match prediction (`1` iff the program and spec payload lists are equal). Report correct/12, exact Clopper–Pearson 95% interval, and a two-sided exact binomial test against null accuracy `0.5`.

`run_judges70.py` constructs both `default_m1l` and `abstain_generic_m1l` by iterating the same M1L rows and passing the same `program_text` and `spec_text` to `build_prompt`; only the instruction rubric differs. The receipt must record this constructor check, its source hash, and coverage of all 64 cell IDs in both arms in each frozen prediction file. The same 12 affected cell IDs therefore occur in both non-stubbed arms.

### 5.2 Targeted mask and falsifiers

Replace only the selected program output span and corresponding spec result span with the identical placeholder `__EXP70_MASKED_BRANCH_LITERAL__` in all 12 affected cells. Leave the other 52 cells byte-identical. Recompute every overlap scorer and all seven LOTO panels on this masked bank.

Prospective falsifiers:

- If the extractor does not return exactly 12 cells or the unmasked exact-match result differs from the plan-QA `12/12` prediction, stop interpretation and inspect the extractor against the frozen text.
- Masking must make the four joint texts identical within each of the three affected tasks. If not, the mask is incomplete and the run fails closed.
- On those masked tasks, any text-only classifier must produce constant predictions within task and therefore exactly `6/12` correct overall; masked affected-cell overlap AUROC and crossed-win must be `0.5`. Any other result indicates feature or fold leakage and blocks a confound-control claim.
- Even a passing mask is a negative control, not proof that the original model calls used semantics rather than literals. If masked or unaffected-task results remain informative, report that residual signal; do not select only the favorable analysis.

### 5.3 Frozen-model sensitivity and mandatory claim scope

Without new model calls, recompute RPS, clipped CE, accuracy, and strict crossed-win for `default_m1l` and `abstain_generic_m1l` on the affected three tasks and unaffected 13 tasks for each of the three frozen models. Validate the raw-JSONL loader by requiring its overall task-RPS/task-CE arrays and strict counts to match `summary70.json`; a mismatch blocks that model arm's sensitivity result.

Regardless of the sensitivity outcome, narrow H70a and H70c's M1L non-inferiority interpretation to: **performance on this crossed bank in the presence of measured branch-literal cues; not branch-literal-independent semantic reasoning**. Do not generalize M0L to M1L. Separately verify that M0L program texts are identical within each task and that each task retains two positive and two negative cells; H70b and H70c's M0L cure remain distinct constructions.

## 6. Deliverables and acceptance evidence

1. `scripts/joint_diagnostics70.py` and deterministic tests, with no network or model invocation.
2. Complete strict-JSON receipts under `results/`, including per-cell features and out-of-fold predictions, fold denominators, input/script hashes, software versions, all metrics and intervals, gate outcomes, mask checks, and reproduction status.
3. Updated `results.md` and `CKPT_exp70_joint.md` with actual counts, uncertainty, negative/inconclusive findings, exact commands, and the mandatory claim narrowing.
4. Acceptance requires all specified panels to return 64/64 out-of-fold cells per bank version, all frozen hashes to match, the mask falsifiers to pass, and a second local run to produce byte-identical JSON receipts.
5. Failure, missing cells, inconclusive intervals, and residual confounding remain visible. Diagnostic completion is not original-gate closure and is not independent model QA.
