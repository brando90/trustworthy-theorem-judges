# Experiment 70 Joint Diagnostics Checkpoint

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/CKPT_exp70_joint.md>

**Created:** 12-25-2026 15:44 CST

**Last updated:** 12-25-2026 16:03 CST

**Worker session:** Omitted from the public record.

## Goal

Complete the missing token-cosine, character-ngram, and joint leave-one-task-out diagnostics on the frozen Experiment 70 bank; keep the original Clopper–Pearson gate separate from the post-run amended accuracy gate; measure or narrow the branch-literal confound; and leave deterministic scripts, JSON receipts, results, and exact reproduction commands. No gate-closure claim is allowed without the runbook's acceptance evidence.

## What ran

- `git -C <worktree-root> rev-parse --short HEAD` returned `82ed00c5`, matching the published base.
- From the worktree, `sha256sum -c experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/INPUT_HASHES.sha256` returned `OK` for all 6 listed files.
- First useful action: verified the base and frozen inputs, then ran the required `sed -n '1,280p' scripts/gate70.py` inspection from the Experiment 70 folder. The script contains token-Jaccard and shared-token-count diagnostics but not the amended token-cosine, character-ngram, or joint classifiers.
- Runtime evidence: this worker's local Vibe session metadata and journal model descriptor identify `mistral-5-0-flash` with `reasoning_effort = max`; approval mode is Auto Approve. Only local deterministic computation is authorized.
- Read `PREREG.md`, Amendment 01, the post-run erratum, both frozen banks, `build_bank70.py`, `run_judges70.py`, `analyze70.py`, plan/results QA, and existing gate/Lean/summary receipts.
- Froze `AMENDMENT_02_JOINT_DIAGNOSTICS_12-25-2026.md` before new analysis. It defines seven fold-fitted LOTO panels, overlap scorers, task-cluster uncertainty, the three-task branch-literal extractor/mask, separate gates, and mandatory M1L claim narrowing.
- `python3 scripts/test_joint_diagnostics70.py` initially passed `7/7` tests after correcting one test's whitespace-normalization expectation. After the attempt-1 dispatch fix, the expanded suite passed `8/8`, including both overlap-only panels over 16 folds.
- Full-run attempt 1 failed before receipts with `KeyError: 'side'`; the scoped fix restricted text construction to TF–IDF panels. Attempt 2, `python3 scripts/joint_diagnostics70.py`, exited `0`: seven panels on original and targeted-masked banks, 224 fold-fitted classifier fits, and `64/64` finite out-of-fold cells per panel per bank.
- `python3 scripts/reproduce_joint_diagnostics70.py` exited `0`: two independent runs produced byte-identical JSON and normalized stdout/stderr. Receipt: `results/reproduction70.json`.

## Results

- Historical and new fold-fitted single-sided panels each measured `32/64 = 0.5000`, CP95 upper `0.6276771371043941`. With `balance_ok=true` and `max_mi=0.0`, the original `CP upper <=0.60` gate is **NOT MET** and the separate amended `accuracy <=0.5001` criterion is **MET**. Legacy global-vectorizer reproduction matched exactly.
- Joint original panels: token 1–2/1–3 and character TF–IDF each `32/64`; explicit-overlap logistic `35/64 = 0.546875` (CP95 `[0.417476, 0.671793]`, AUROC `0.520996 [0.497070, 0.565930]`); random forest `31/64 = 0.484375` (AUROC `0.491211`). Masked overall logistic is `32/64`, forest `33/64`, and TF–IDF panels `32/64`; mixed findings are preserved.
- Raw overall AUROC includes token-cosine `0.51318359375 [0.495117, 0.538574]`, character-ngram Jaccard `0.52001953125 [0.500000, 0.561523]`, and character-ngram cosine `0.50244140625 [0.486328, 0.530762]`. Existing token-Jaccard `0.5205078125` and shared-count `0.5185546875` reproduced exactly. Full per-family, affected/unaffected, and per-n intervals are in `results.md` and the JSON receipt.
- Branch-literal exact match measured `12/12 = 1.0000` (CP95 `[0.7353515306029488, 1.0]`, exact two-sided binomial `p=0.00048828125` against null `0.5`). The mask left `52` cells byte-identical, collapsed `3/3` affected tasks, and every masked affected panel/scorer met the prospective chance negative control (`6/12` and AUROC/CW `0.5` for panels; AUROC/CW `0.5` for scorers).
- Frozen-model loaders matched `summary70.json` exactly. Every model/arm had accuracy `12/12` affected and `52/52` unaffected, with strict CW `3/3` and `13/13`; intervals and RPS/CE values are in `results.md`. H70a and H70c M1L claims are narrowed to this cue-bearing bank, not branch-literal-independent semantic reasoning. M0L remains separate: program invariant `16/16` tasks and spec-side label balance `16/16`.
- Reproduction SHA-256: `joint_diagnostics70.json` `d320a4ca56505026059bf2e55b616b8768bc21530693a5e0f7b7ea7617b60ed4`; `joint_diagnostics70_predictions.json` `f7878c5c1d7936619570684646a530d2f588ffb046381b01e7f8f671b0263431`. No original-gate closure is claimed.

## Stuck / blocked

- No execution blocker remains. Attempt 1's `KeyError: 'side'` was fixed and preserved in the log; attempt 2 and independent reproduction both exited `0`.
- The project-wide `scripts/check_project.py` is intentionally not run by this worker: it invokes other experiments and walks repository JSON, outside the assigned Experiment-70-only and sealed-data scope. Owned deterministic tests and integrity checks passed instead: `8/8` tests, strict JSON/count assertions, current input and reproduction hashes, campaign hashes `6/6`, `git diff --check`, credential/whitespace scans, and a second full Markdown read.
- Remote refresh, push, email, other contact, new model calls, paid API, new accounts, and sealed Wave-2 data remain prohibited. Coordinator integration is pending and is not a worker execution blocker.

## Next steps

1. Coordinator verification command from the Experiment 70 root: `python3 scripts/test_joint_diagnostics70.py && python3 scripts/reproduce_joint_diagnostics70.py`.
2. Coordinator compares the regenerated hashes with `results/reproduction70.json`, inspects the owned diff, and mirrors/integrates only the Experiment 70 files and worker-specific campaign records.
3. Preserve the original-gate failure and M1L claim narrowing in any integration; do not claim gate closure or generalize M0L to M1L.

## Brando to-do

- None. The coordinator mirrors and integrates verified worker outputs; this worker will not push or contact anyone.

## Log

- 12-25-2026 15:44 CST | `worker` | Launch verified at `82ed00c5`; 6/6 input hashes OK; runtime `mistral-5-0-flash`/`max`; live ledger created. | `experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/CKPT_exp70_joint.md`
- 12-25-2026 15:48 CST -- Amendment 02 frozen prospectively after full protocol/bank/receipt inspection; implementation phase started; no amended diagnostic cells run.
- 12-25-2026 15:52 CST -- `scripts/joint_diagnostics70.py` compiles and 7/7 unit tests pass; branch-literal exact match measured 12/12 (CP95 [0.7353515306029488, 1.0], p=0.00048828125); mask collapse verified in 3/3 tasks; full panels pending.
- 12-25-2026 15:53 CST -- Full-run attempt 1 failed with `KeyError: 'side'` before receipts; fixed overlap-panel dispatch and added regression coverage; rerun pending.
- 12-25-2026 15:53 CST -- Scoped fix compiles and 8/8 tests pass, including both overlap-only panels over 16 folds; full rerun starting.
- 12-25-2026 15:55 CST -- Full attempt 2 exited 0: all 7 panels x 2 banks returned 64/64 OOF cells; original gate false, amended single-sided accuracy criterion true; branch 12/12 and masked negative control passed; mixed masked findings and M1L narrowing recorded.
- 12-25-2026 15:56 CST -- Independent two-run reproduction passed byte-identically for both JSON artifacts and normalized stdout/stderr; reproduction hashes and coordinator next command recorded.
- 12-25-2026 15:58 CST -- Final owned verification passed: 8/8 tests, strict JSON/count/hash assertions, campaign hashes 6/6, diff/credential/whitespace checks, and second full Markdown read. Worker status complete; coordinator integration pending; no gate closure claimed.

## Coordinator verification addendum (12-25-2026 16:03 CST)

- The coordinator independently ran `python3 scripts/test_joint_diagnostics70.py` and `python3 scripts/reproduce_joint_diagnostics70.py`: `8/8` tests passed and reproduction returned `PASS` with byte-identical JSON and normalized stdout/stderr.
- All nine owned files retained their pre-verification SHA-256 values. Independent JSON assertions confirmed seven panels on two banks, 16 folds and 64 finite out-of-fold cells per panel/bank, separate original/amended gate outcomes, the `12/12` branch-literal result, and the `52`-cell unchanged mask control.
- The original Clopper–Pearson gate remains **NOT MET**. No gate closure or branch-literal-independent M1L claim is made. Public checkpoint identifiers and local paths were sanitized before integration.
