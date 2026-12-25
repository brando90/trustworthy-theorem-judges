# Experiment 83 Risk-Control Restoration Checkpoint

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/CKPT_exp83_risk.md>

**Created:** 12-25-2026 15:44 CST
**Last updated:** 12-25-2026 16:52 CST
**Status:** LANDED AS `dfa9e426`; DETERMINISTIC VERIFICATION AND INDEPENDENT RE-REVIEW COMPLETE; `agy` QA PENDING; ORIGINAL PROTOCOL AND PROBABILITY PROOF NOT CLOSED

## Goal
Restore the preregistered Experiment 83 probability claim and four-benchmark, 1,000-task-disjoint-split protocol, or explicitly narrow every claim and document any prospective replacement. Keep population-risk miscoverage distinct from finite held-out exceedance and report selection, unconditional acceptance, and conditional acceptance separately.

## Launch verification
- **Actual HEAD:** `82ed00c5ff4087557fb887746c9f0e4d2846459c` (`git rev-parse --short HEAD` returned `82ed00c5`). This matches the explicit worker instruction.
- **Input-hash acknowledgement:** `sha256sum -c experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/INPUT_HASHES.sha256` returned `OK` for all 6/6 listed files. The hash file comment names base `055dd50c656bf44e983f6284333f49fc2f7e4835`, and the dispatch manifest also names `055dd50c`; those comments do not match the actual detached HEAD. The file bytes themselves verify at actual HEAD `82ed00c5`; the discrepancy is preserved rather than silently resolved.
- **Worktree status at launch:** clean (`git status --short` printed nothing).
- **Actual runtime model:** `mistral-5-0-flash`, confirmed by the active Vibe configuration and the dispatch manifest; no model switch was made.
- **Actual runtime effort:** session default; the active model has no explicit `thinking` setting in the Vibe configuration and the session tools expose no exact effort level. Recorded as `default (exact level unavailable)` rather than inferred.
- **Approval mode:** Auto Approve, as dispatched. CPU Python and Lean only; no model batch, paid API, account, push, outward contact, or sealed Wave-2 access.
- **First useful action:** ran `sed -n '1,260p' scripts/run_exp83.py` from the Experiment 83 folder before computation. Inspection found that the script writes into forbidden `paper_latex/`, labels a bar “Theorem 1, Ours” without the corresponding probability proof, and calls a 20,000-task Monte Carlo estimate “exact population” risk.
- **Repository goal source:** the experiment README is absent; the repository `AGENTS.md` goal was read and used. No shared index, canonical checkout, manuscript, or other experiment was edited.

## What ran
- Read all dispatched inputs, source preregistrations, frozen loaders, bank/prediction schemas, and prior QA evidence; verified HEAD `82ed00c5`, 6/6 input hashes, and Lean 4.22.0 through `elan`.
- Wrote Amendment 02 before panel outcomes; narrowed formal claims to five deterministic declarations and saved direct build, axiom, and SHA-256 receipts.
- Rewrote the CPU runner and added unit, numerical, independent-audit, and reproduction scripts. All outputs stay inside Experiment 83.
- Ran `EXP83_RUN_TIMESTAMP='12-25-2026 15:53 CST' python3 scripts/run_exp83.py`: 12,000 primary split evaluations per method, plus 3,000 Exp79 and 3,000 finite-population evaluations per method.
- Ran `python3 scripts/test_run_exp83.py` (10/10 passed, zero skipped), exact p-value enumeration (450/450), `python3 scripts/audit_exp83.py` (36 cells and 36,000 split-method evaluations, zero mismatches), and `python3 scripts/reproduce_exp83.py` (four artifacts byte-identical).

## Results
- Input denominators: Exp50 175/175 items (50 tasks, 449 ratings); Exp68 96/96 (24 tasks); Exp70 63/64 (16 tasks); Exp81 120/120 (40 tasks); Exp79 secondary 72/72 (24 tasks).
- **H83a:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; prospective available-case **PASS 12/12 pairs**. **10/12 pairs have zero clustered selections**. Exp50 alpha 0.15 has 42/1000 exceedance, rate 0.0420, Wilson 95% CI `[0.0312, 0.0563]`, and 257/1000 selections; Exp81 alpha 0.15 has 0/1000 exceedance and 1000/1000 selections. Every other primary clustered pair has zero selections and zero exceedance, Wilson upper bound 0.0038. The pass is mostly abstention, not proof of practical benefit.
- **H83b:** original-literal `NOT_EVALUABLE_AS_WRITTEN`; prospective available-case **FAIL 1/4 panels**. Exp50 naive rates are 0.1200 `[0.1013, 0.1416]`, 0.1430 `[0.1227, 0.1661]`, and 0.1970 `[0.1735, 0.2228]`; Exp68/70/81 are zero at all alphas. Exp79 secondary naive exceedance is also zero at all alphas.
- **Population distinction:** finite-population clustered miscoverage is 0.0040 `[0.0016, 0.0102]`, 0.0030 `[0.0010, 0.0088]`, and 0.0090 `[0.0047, 0.0170]`; naive rates are 0.1030 `[0.0857, 0.1234]`, 0.0670 `[0.0531, 0.0842]`, and 0.1450 `[0.1245, 0.1682]`. Risk is exact only for the declared 20,000-task finite population.
- Selection, unconditional acceptance (zero on non-selected splits), conditional acceptance, counts, and intervals are tabulated in root `results.md` and `results/generated_results83.md`; complete machine-readable evidence is in `results/summary83.json` and `results/splits83.json`.
- Lean narrowed-claim gate: **PASS 5/5 deterministic declarations**. Three channel lemmas use no axioms; the other two use only `propext` and `Quot.sound`. No probability theorem was proved.
- Historical `AMENDMENT_01` summary preserved at `results/summary83_amendment01_historical.json`, SHA-256 `a575d22ce81e3fdabcb1655d9822b47f664d9e3e41433faa0f03693db0e6d1d9`.
- **Report consistency:** a transient first report showed Exp81 alpha 0.15 with zero clustered selections. Current source and unchanged saved splits produce 1000/1000, match the independent audit, and reproduce byte-identically. The verified zero-selection count is 10/12, not the initial manual 11/12. The transient cause was not identified and is disclosed for QA.

## Stuck / blocked
- Original-literal restoration is under-specified because Exp83 does not name model/arm lanes for Exp68/70/81 and H83b lacks a panel/alpha quantifier. Prospective choices are not described as original.
- Exp70 lacks `default_m1l__T3_state_interval_01_contains__A__S_B`; Opus also lacks one and Neon five. No model rerun or imputation was performed, so original full-panel closure remains unresolved.
- The transient Exp81 report discrepancy has no identified root cause, although current artifacts pass independent recomputation and byte-identical reproduction.
- Independent `agy` light QA remains for the coordinator; this worker did not dispatch it.
- Repository-wide `scripts/check_project.py` and the paper build were not run: the former recursively reads out-of-scope JSON/paper inputs and the latter writes forbidden `paper_latex/` outputs. Experiment-scoped deterministic checks were run instead.

## Next steps
1. Worker scope is complete: final JSON parsing, `git diff --check`, scoped path inspection, and value-suppressing secret scan passed; generated `__pycache__` files were removed. No commit or push was made.
2. Coordinator: dispatch `qa/AGY_RESULTS_REQUEST.md` through the existing `agy` light-QA route (`1 model, 1 stage`) and deterministically retest any fixes.
3. Coordinator integration command after review: inspect the Experiment 83 diff in this detached worktree, then integrate only the owned folder; preserve the original-protocol, Exp70, and transient-report limitations.

## Brando to-do
- Coordinator/Brando: resolve the stale `055dd50c` base comment versus actual published worker base `82ed00c5` during integration.
- Coordinator/Brando: decide whether the missing Exp70 prediction may be recovered from an authorized existing receipt; this worker will not run a model or edit Experiment 70.
- Coordinator: review the disclosed transient Exp81 discrepancy and dispatch the remaining independent `agy` light-QA pass.

## Log
- 12-25-2026 15:44 CST | `mistral-5-0-flash`, default effort (exact level unavailable) | Launch verification passed at `82ed00c5`; 6/6 input hashes OK; protocol restoration checkpoint and live results ledger created before computation.
- 12-25-2026 15:48 CST | Input inspection completed; Exp70 63/64 limitation recorded; p-value numerical check 450/450; narrowed Lean 4.22.0 build and axiom check passed 5/5 deterministic declarations, with no probability claim.
- 12-25-2026 15:52 CST | Corrected runner and tests landed; smoke panels passed; pre-run suite passed 9 checks with 1 full-summary skip; Wilson boundary and test constant fixed; frozen 1,000-split run next.
- 12-25-2026 15:53 CST | Full prospective run completed: H83a PASS 12/12 with 10/12 zero-selection pairs; H83b FAIL 1/4; original-literal verdicts remain not evaluable.
- 12-25-2026 15:56 CST | Tests 10/10, p-value checks 450/450, independent audit 36/36 cells and 36,000 evaluations, and four-file byte-identical reproduction passed; QA request and live results ledger written; final scope checks next.
- 12-25-2026 16:00 CST | Worker scope complete: 23 Git paths all inside Experiment 83, 9 JSON files parsed, 26 files scanned with zero whitespace/conflict/secret findings, and `git diff --check` passed; no commit or push made.

## Coordinator verification addendum (12-25-2026 16:14 CST)

- Independent coordinator runs passed `10/10` tests, `450/450` numerical checks, `36/36` audited cells covering `36,000` split-method evaluations, four-artifact byte-identical reproduction, and direct Lean compilation with the expected five declaration-level axiom receipts.
- Independent JSON assertions confirmed all saved task-disjoint splits, `12,000` primary evaluations per method, the exact Exp70 missing identifier, prospective H83a `12/12` with `10/12` zero-selection pairs, and prospective H83b `1/4` panels.
- The historical Amendment 01 summary is byte-identical to base `82ed00c5`. The stale hash-manifest comment remains preserved; the actual worker base and all six listed input hashes were independently verified rather than rewriting the frozen manifest.
- A metadata-only test-receipt timestamp fix was applied and deterministically retested. Public documentation links were activated, the Lean JSON project path was made relative, and the Lean hash receipt was updated with the original worker JSON hash preserved in a comment.
- Original-protocol closure, probability-proof closure, the Exp70 missing cell, and the transient-report root cause remain open. Independent `agy` light QA is still pending.

## Amendment 03 coordinator correction addendum (12-25-2026 16:26 CST)

- Independent review found a definite fractional-loss defect in Amendment 02's floor rule. The coordinator reproduced the exact counterexample: floor rejection probability `0.07556639978421677` at nominal `0.05`, above both `0.05` and `0.07`. Invalid floor artifacts are preserved under explicit `_floor_invalid` names; a private pre-correction backup is also retained in the coordinator evidence folder.
- Amendment 03 was frozen at 16:20 CST before corrected benchmark execution. It adopts the published LTT ceiling formula, method-specific denominators, explicit post-run verdict labels, and side-by-side conditional reporting. The original preregistration and all earlier amendments remain preserved.
- Corrected execution completed at 16:22 CST with unchanged split SHA-256 `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`. Final summary SHA-256 is `5642af14199bd0f74f73c97bfa26696a6fa94861ebbe5b91589f2238afbc179d`. Canonical panel objects were unchanged by the later reporting-only clarification.
- Verification passed `13/13` tests with zero skips, 450 binary and 7,920 fractional numerical cases, `36/36` audited cells covering `36,000` split-method evaluations with zero mismatches, four-artifact byte-identical reproduction, saved-interval checks, and direct Lean compilation with the expected five declaration-level axiom receipts.
- Original-literal H83a/H83b remain not evaluable. Post-run H83a is an unconditional PASS at `12/12`, but `10/12` pairs have zero selections and Exp50 alpha `0.15` has conditional `11/120 = 0.091667` with Wilson 95% `[0.051957, 0.156708]`, above `0.07`. Post-run H83b is FAIL at `1/4`. No practical, selected-split, population-risk, original-protocol, or probability-proof closure is claimed.
- Exp70 remains `63/64` with the exact named missing cell and no imputation. The Exp81 transient root cause remains unidentified. Independent correction re-review, integration, and `agy` light QA (`1 model, 1 stage`) remain pending.
- Provenance follow-up: the worker base reverified `6/6` campaign hashes, while the correction parent verifies `5/6` because external commit `30e2f1b3` changed `experiments/README.md`. All numerical real-panel source records and the finite-population construction match Amendment 02 exactly. `results/provenance83_amendment03.json` records expected/actual hashes; neither the external index nor the frozen manifest was overwritten.
- Execution-safety follow-up at 16:38 CST found that the original `_floor_invalid.py` sources retained active output paths. Exact originals were hashed and preserved privately; public sources are now `.py.txt` audit copies that raise `EXECUTION DISABLED` immediately after the future import and before other imports or writes. A new regression test executes both copies, checks the explicit failure, and verifies every result hash remains unchanged. The suite now passes `14/14`; independent audit and four-file reproduction still pass, with summary SHA-256 `5642af14199bd0f74f73c97bfa26696a6fa94861ebbe5b91589f2238afbc179d` and splits `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501` unchanged.
- Final coordinator validation at 16:38 CST passed `84/84` checks with zero failures: all current receipt/source hashes, 15 JSON files, 18 relative links, 36 public files, 11 numerical provenance sources, canonical-panel equality, active ceiling code, execution-disabled historical copies, sensitive-pattern scan, and direct/staged/unstaged whitespace checks. No commit or push has occurred; independent re-review is still running.

## Post-review blocker-fix addendum (12-25-2026 16:44 CST)

- The first independent re-review found two concrete blockers: H83b reused H83a pair records with ambiguous generic `pass: true` fields, and `qa/results_qa_codex.txt` lacked a historical/superseded label. H83b now has 12 naive-specific diagnostic records with threshold `0.05`, no generic `pass`, and `3/12` above delta; the panel-level verdict remains FAIL `1/4` and is explicitly not a 12-pair vote. The old Codex REJECT is now labeled HISTORICAL / SUPERSEDED for Amendment 02 base `82ed00c5` only.
- The reviewer also identified an epsilon-boundary caveat. A decisive pre-change in-memory test compared literal unshifted ceiling against the shifted implementation: every saved panel matched exactly, all `450` binary and `7,920` fractional cases passed, and the reviewer case changed from shifted `k=3`, `p=0.04778229776588165` to literal `k=4`, `p=0.0555111512312964 > 0.05`. Private decisive receipt SHA-256 is `c180fd2e2af9afcbbdc3f9cd1ec89dfd16b124a249bc640abe9251bdbad3e90a`.
- Frozen Amendment 03 section 4 originally instructed the epsilon shift. Section 9 now records a post-run erratum superseding only that implementation detail; the frozen text was not rewritten. The 16:42 CST run preserved all panels, H83a pairs, H83b panel records, completion flags, and splits exactly. Current summary SHA-256 is `bb54966293e730b3ef023dd21f396a851d260156f5ab710e83a274458c0440a6`; generated report SHA-256 is `46f5daa1f806c7b8af4091c2931c7c08a419200422a02d2f0234fac643b06815`; splits remain `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501`.
- Current verification passes `14/14` tests, `36/36` cells and `36,000` evaluations plus 12 H83b pair and four panel records, four-file byte-identical reproduction, and `84/84` coordinator checks. Independent re-review later resolved the blockers with no new concrete blocker; landing and `agy` light QA remain pending. No original-protocol, independence, population-risk, or probability-proof closure is claimed.
- Final review follow-up at 16:48 CST: independent re-review resolved both prior blockers and the literal-ceiling caveat with no new concrete blocker. Its non-blocking metadata note found the binary worst-excess maximum was clamped at `0.0`; initializing at negative infinity now reports the observed `-0.001022635770835903` at `n=29`, `alpha=0.15`, `delta=0.01`, rejection probability `0.008977364229164097`. Tests `14/14`, audit, and reproduction pass again; summary, generated report, panels, verdicts, and splits are unchanged. Landing and `agy` light QA remain pending.

## Landing addendum (12-25-2026 16:52 CST)

- [dfa9e4261b2d35985a58fe1b950dc3e34b36672b](https://github.com/brando90/trustworthy-theorem-judges/commit/dfa9e4261b2d35985a58fe1b950dc3e34b36672b) was pushed with `git push origin HEAD:main`; fetch then showed `HEAD == origin/main == dfa9e4261b2d35985a58fe1b950dc3e34b36672b` and `git status --porcelain` empty.
- Post-commit tests passed `14/14`, independent audit passed `36/36` cells and `36,000` evaluations plus 12 H83b pair and four panel records, and reproduction was four-file byte-identical. Direct Lean compilation output exactly matched `results/lean_build83.txt`; all four Lean receipt hashes passed. The coordinator validator passed `84/84`, and every committed blob matched the pre-commit scanned candidate.
- Independent re-review found no concrete blocker. Original-protocol, independence, population-risk, and probability-proof closure remain unclaimed; `agy` light QA (`1 model, 1 stage`) remains pending.
