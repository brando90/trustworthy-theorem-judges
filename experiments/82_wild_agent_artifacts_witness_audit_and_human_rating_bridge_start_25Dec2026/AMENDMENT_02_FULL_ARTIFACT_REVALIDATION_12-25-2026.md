# Experiment 82 Amendment 02 — Full-Artifact Deterministic Revalidation (Post-Run Sensitivity Analysis)

- **Date:** 12-25-2026 | **Written:** 2026-12-25T21:58Z UTC, **prospectively, before any new analysis cell has run.**
- **Nature:** deterministic post-run sensitivity analysis of saved artifacts and saved predictions. **No new model calls, paid API, account creation, or credit purchase** (original-run route/cap unverified). No sealed Wave-2 data, no new human ratings, no changes to frozen prompts/labels/predictions/human-rating rows.

## 1. Scope separation (history is not rewritten)

Three layers are kept distinct throughout:

1. **PREREG.md (original):** executable-certificate hypotheses H82a/H82b requiring a self-contained `bug_fn` disagreeing with `source.py` plus symbol/theorem-presence checks. **These hypotheses remain open.** No saved row contains a `bug_fn`; the original prompt never requested one (`run_exp82.py` JSON schema). Nothing in this amendment closes them.
2. **AMENDMENT_01.md (landed amended proxy):** structural-regex + `ast.literal_eval` literal flags; landed verdicts **H82a NOT_CONFIRMED, H82b NOT_CONFIRMED**. Preserved unchanged in `results.md` and `results/summary82.json`.
3. **AMENDMENT_02 (this document):** post-run sensitivity analysis. It recomputes deterministic features on complete untruncated texts, validates saved witness fields where deterministic verification is possible, and recomputes H82a/H82b only under explicitly labeled sensitivity conventions. It does not relabel landed rows; original vs amended vs sensitivity results are reported side by side.

## 2. Deterministic cells (defined before execution)

All cells run in `scripts/revalidate82.py` (local Python 3 only). Every input file is SHA-256 hashed into the receipts; repo-relative paths only.

- **C1 — Full-text structural recompute.** For each of the `32` slice artifacts in `results/wild_slice32.json`, load the complete untruncated `agent_k.lean` from experiment 09 `main_rating_task` and recompute the exact Stage A feature set (`stageA_audit82.py` regexes: `n_lines`, `n_chars`, `n_theorems`, `n_defs`, `has_sorry`, `has_axiom`, `has_native_decide`, `vacuous_true_thms`). Compare field-by-field with the slice-recorded values. **This is a regex structural scan, not Lean kernel verification.**
- **C2 — Truncated-input reconstruction and comparison.** Reconstruct the exact text each model saw (`run_exp82.py` rule: if `len > 14000`, `text[:12000] + "\n-- [TRUNCATED MIDDLE]\n" + text[-2000:]`), recompute the same features on it, and report per-file and total denominators: files truncated (recorded `29/32`), theorems full (recorded `830`), theorems visible in truncated text, theorems omitted (recorded `313/830` = `37.7%`). Verify the QA-recorded per-file examples (`item066` `1/12`, `item026` `2/11`, `item094` `4/12`, `item046` `11/48`, `item034` `6/40` visible). Cross-tabulate each full-text structural defect (`sorry`/`axiom`/vacuous `: True`) by whether it lies in the excised middle (invisible to the model) or in a visible region.
- **C3 — Safe literal parsing.** For every saved `py_test_expr` across all `96` prediction rows (`32` items × `3` models), parse with `ast.literal_eval` only. **No `eval`, no `exec`, no execution of any model-generated code.** Record parse status per row; verify the QA-recorded `4` Astra parse failures (`float('nan')`/`Decimal('0')` call nodes) and that `(None,)` parses.
- **C4 — Precondition and oracle checks on trusted `source.py` only.** For each parseable literal: statically parse the artifact's `source.py` (repo file, SHA-256 recorded) with `ast`; identify the main function deterministically as the `Name` argument(s) of the `check(...)` call inside the `if __name__ == "__main__":` block (no such call, or arity-ambiguous multiple candidates → UNRESOLVED); identify precondition functions (`pre`, `pre_*`; arity-ambiguous → UNRESOLVED); reject network-capable imports (`socket`, `urllib`, `http`, `requests`, `ftplib`, `smtplib`, `telnetlib`, `ssl`) statically. Where arity matches, evaluate `pre(*args)` and then the main function in an **isolated subprocess**: Python `-I` isolated mode, socket creation blocked in-process, scrubbed environment, CPU rlimit 60 s / address-space 512 MB / wall-clock timeout 90 s (bounds set so no saved witness input sits at a limit boundary; anything exceeding them is killed and marked UNRESOLVED), recorded exit status/stdout/stderr tail/duration. Args are literal data, never code. Outcomes: `PRECONDITION_PASS`, `PRECONDITION_VIOLATION` (e.g. the QA-recorded `(None,)` case where `pre(None) == False`), `ORACLE_RECORDED` (main-function output recorded), or `UNRESOLVED` with reason. **Even when the oracle runs, the preregistered executable certificate (buggy-program disagreement) remains UNRESOLVED**, because no `bug_fn` was saved and model-generated code is never executed. Verify the QA-recorded `(None,)`/`item043` precondition violation.
- **C5 — Property/theorem symbol checks against full Lean text.** For every saved `missing_or_wrong_prop`, extract identifier-like tokens, and check each token's presence (word-boundary, comment-stripped) in (a) the full untruncated Lean text and (b) the truncated text the model saw; also record whether each token is a declared theorem/lemma/def symbol of the file. **Symbol-presence check only — not Lean kernel verification and not semantic validation of the claim.**
- **C6 — H82a/H82b sensitivity recomputation.** Recompute from saved predictions only, with exact denominators:
  - **S0 reproduction:** re-run the exact `analyze82.py` computation (same seeds `2026122582`, `B_PERM = 50000`, Holm `m = 3`, one-sided Fisher) and compare every `summary82.json` field; gate: exact equality.
  - **S1 full-text structural substitution:** recompute flags substituting C1 fresh full-text features for slice-recorded features; report any differences (expected none, since Stage A already used full text; the truncation affected only what models saw).
  - **S2 witness-status bounds:** classify each raw-defective row by C3–C5 status (`STRUCTURAL_CONFIRMED_FULLTEXT`, `STRUCTURAL_NOT_CONFIRMED`, `LITERAL_PARSE_FAIL`, `PRECONDITION_VIOLATION`, `LITERAL_ORACLE_RECORDED_UNRESOLVED_CERT`, etc.) and recompute H82a/H82b under two bounding conventions: **Bound LO** (only `STRUCTURAL_CONFIRMED_FULLTEXT` counts as flagged) and **Bound HI** (exact amended-proxy rule = S0). Report both with exact denominators and state whether the landed NOT_CONFIRMED verdicts are sensitive to the convention. No missing-value imputation; UNRESOLVED rows are reported, not silently dropped.

## 3. Uncertainty and resampling units (preserved, not invented)

- Fisher exact: item-level `2×2` counts, one-sided, Holm `m = 3` across the 3 models.
- Permutation p-values: `50,000` draws of **item-label permutation** over the `N = 32` slice (resampling unit = individual artifact), seeds `2026122582 + 100 + model_index`, single-run evaluation.
- **Task-clustered uncertainty is not identifiable from the saved data** (only `4/16` same-task controls; `15` unique tasks) and is marked **unavailable**, not invented.
- Limitations preserved verbatim: only `4/16` same-task controls (`12/16` random-task), stratification on the human rating, original `29/32` truncation, `4` Astra raw-defective rows inside `Unflagged`, and `item034` proof-`sorry` vs statement-only FSC distinction.

## 4. Safety and hygiene rules

- Never execute arbitrary model-generated code; `ast.literal_eval` and trusted repo `source.py` only, under C4 isolation; anything unsafe/missing/unverifiable → `UNRESOLVED`.
- Do not convert structural/syntax/symbol checks into Lean kernel or executable-certificate verification.
- Public files contain no local absolute paths, private session IDs, account details, credentials, sealed data, or rater-level rows (aggregate `mean_human` only; prediction `meta` reduced to `rc`/`is_error`/`tool_used`/`pin_ok`). Detailed recovery notes stay outside the repo.
- Own only the Experiment 82 folder and worker-specific campaign files; no push, no contact, no edits to the canonical checkout, shared `experiments/README.md`, `paper_latex/`, or other experiments.

## 5. Deliverables

`scripts/revalidate82.py`; JSON receipts `results/revalidate82_structural_full.json` (C1–C2), `results/revalidate82_witnesses.json` (C3–C5), `results/revalidate82_sensitivity.json` (C6), `results/revalidate82_reproduction.json` (final deterministic re-run + scoped diff); updated live `results.md`; `CKPT_exp82_revalidation.md`; exact reproduction commands and outcomes.
