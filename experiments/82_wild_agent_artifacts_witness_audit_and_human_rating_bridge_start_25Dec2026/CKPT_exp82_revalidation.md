# CKPT — Experiment 82 deterministic full-artifact revalidation

**Status:** LANDED AS `e544a92e` (worker and independent verification complete; post-rebase checks passed; original executable-certificate hypotheses remain open)
**Started:** 2026-12-25T21:54Z (UTC)
**Last updated:** 2026-12-25T22:54Z (UTC)

## Launch acknowledgement (recorded before meaningful execution)

- **Actual HEAD:** `1726e128aa71027117a99eac2371007a185f8641` (`git rev-parse HEAD` in the assigned detached `exp82` worktree; `git status --porcelain` clean at launch). Matches the required `1726e128`.
- **Input hashes:** `sha256sum -c experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/INPUT_HASHES_exp82.sha256` from the worktree root → **16/16 OK**.
- **Actual runtime model:** `mistral-5-0-flash` (read from the local Vibe session runtime state `session_metadata.active_model`, not guessed).
- **Actual reasoning effort:** `max` (same source, `session_metadata.reasoning_effort`).
- **Approval mode:** Auto Approve (same source, `session_metadata.agent_name = auto-approve`); deterministic local commands only.
- **Harness:** Vibe Desktop attached worker session started by the campaign coordinator; zero new model calls, zero paid API calls, zero account creations, zero credit purchases.
- **First useful action:** (1) HEAD + 16/16 hash verification at 2026-12-25T21:54Z; (2) the runbook's first inspection command at 2026-12-25T21:55Z: `results/preds82_claude-opus-5-5.jsonl` → `rows 32`, keys `['attempt', 'defect_type', 'item_id', 'meta', 'missing_or_wrong_prop', 'model', 'p_valid', 'prompt_sha256', 'py_test_expr', 'raw', 'status', 'stratum', 'task', 'ts_utc', 'verdict']`.

## Goal

Revalidate the saved Experiment 82 structural/literal flags against complete, untruncated wild Lean artifacts and safely check saved witness evidence where deterministic verification is possible. Post-run sensitivity analysis only: preserve the landed amended-proxy H82a/H82b NOT_CONFIRMED outcomes; do not claim the original executable-certificate hypotheses are closed.

## What ran

All cells defined prospectively in `AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md`, implemented in `scripts/revalidate82.py` (Python 3.11.6, numpy 2.2.6, scipy 1.16.3; no model calls):

- **C1** full-untruncated structural recompute on all 32 slice artifacts vs slice-recorded features.
- **C2** exact truncated-input reconstruction (run_exp82.py rule) vs full text; theorem denominators; structural-marker visibility (head/middle/tail); checks of the recorded 29/32 and 313/830 claims and the 5 QA per-file examples.
- **C3** `ast.literal_eval` parsing of all 24 saved `py_test_expr` values (never eval/exec).
- **C4** precondition + oracle checks on trusted repo `source.py` only, in isolated subprocesses (`python -I`, socket blocked, RLIMIT_CPU 60 s / AS 512 MB / NOFILE 64, scrubbed env, wall timeout 90 s, exit status recorded); 18 jobs.
- **C5** property/theorem symbol-presence checks against full and truncated Lean text.
- **C6** H82a/H82b sensitivity: S0 exact reproduction of analyze82.py, S1 full-text structural substitution, S2 witness-status bounds (Bound LO structural-only vs Bound HI amended proxy).
- **REPRO** three consecutive full runs + formal `--check-reproduction`; scoped `git status --porcelain` diff; public-hygiene grep scan.

## Results

- **C1:** 32/32 files match slice-recorded features, 0 mismatches.
- **C2:** all recorded claims reproduce exactly — 29/32 truncated; 830 full theorems; 517 visible; **313/830 (37.7%) omitted** (audit-based and position-based counts agree); QA examples `item066` 1/12, `item026` 2/11, `item094` 4/12, `item046` 11/48, `item034` 6/40 all match. Structural markers: 21 raw total = 0 head / **15 middle (invisible to models)** / 6 tail. Only 3 files carry structural defects (`item093`, `item018`, `item034` = the 9 structural flags), each with ≥1 visible tail marker; truncated audit booleans equal full-text booleans for all 3.
- **C3:** 33/96 raw defective; 24 with `py_test_expr`; 20 parse OK, **4 parse FAIL** (`item046`, `item063`, `item070`, `item091`, all Astra — matches QA-recorded 4).
- **C4:** 18 oracle jobs → 16 ORACLE_RECORDED, 1 ORACLE_RAISED (`item041` Astra complex args → TypeError), 1 **PRECONDITION_VIOLATION** (`item043` Astra `(None,)`, `pre(None)==False` — QA claim verified; this row was counted flagged in the landed proxy), 2 UNRESOLVED_NO_MAIN_IDENTIFIED (task_24 `check()` takes no candidate; `item037`/`item064`). All 18 wrapper subprocesses exited `0` after outcome capture; the statuses are outcome classes, not wrapper exit codes. Recorded outputs include `prime_fib(11)=2971215073` (matches Astra's saved `item094` claim) and `prime_fib(12)=99194853094755497`. **All executable certificates remain UNRESOLVED** (no `bug_fn` saved; model code never executed).
- **C5:** 20/33 raw-defective rows name ≥1 declared symbol of the full Lean text; per-row full/truncated presence in the receipt. Symbol presence only, not kernel verification.
- **C6:** S0 reproduces `summary82.json` with **0 field diffs**; S1 has **0 differences vs S0**; Bound LO (structural-only): 2/16 low vs 1/16 high per model, Fisher Holm 1.0000, ΔHuman -0.236 (perm Holm 1.0000); Bound HI = landed table. **H82a/H82b NOT_CONFIRMED under every convention** (landed, S0, S1, LO, HI) — verdicts insensitive to the deterministic bounds. Uncertainty: item-level Fisher + 50,000-draw item-label permutation (unit = individual artifact); **task-clustered uncertainty UNAVAILABLE** (15 unique tasks, 9 low tasks, 6/16 high share any task with low recomputed; 4/16 1-to-1 recorded). Limitations preserved; no imputation.
- **REPRO:** consecutive runs byte-identical payload hashes; formal check `all_equal: true`; 15/15 frozen landed inputs match (live `results.md` ledger hash recorded outside the payload so reproduction is stable across runbook-mandated ledger edits). An earlier 10 s CPU rlimit sat at the `prime_fib(12)` cost (~9.7 CPU-s) and flipped its outcome between runs; bounds raised to 60 s CPU / 90 s wall (documented in receipt + AMENDMENT_02) and stability re-verified. A reproduction-contract flaw (live `results.md` hash embedded in the payload) was found and fixed before finalizing.
- **Scoped diff:** only the Experiment 82 folder changed (8 files: modified `results.md`; new `AMENDMENT_02…md`, `CKPT_exp82_revalidation.md`, `scripts/revalidate82.py`, 4 `results/revalidate82_*.json`). No other path touched. Hygiene scan: no absolute paths, session IDs, account details, credentials, sealed data, or rater-level rows in any new public file.

## Stuck / blocked

- None for this assignment. Original-protocol new model run remains blocked (route/cap unverified) and was not needed. Two witness rows (`item037`/`item064`) are UNRESOLVED_NO_MAIN_IDENTIFIED by design (task_24 `check()` takes no candidate argument); all executable certificates are UNRESOLVED by construction (no saved `bug_fn`; model code never executed).

## Next steps

1. Coordinator: inspect the 8 changed files in the `exp82` worktree, then land per campaign process (worker was instructed not to push).
2. Coordinator: mirror the C2/C4/C6 numbers into the campaign ledger; the manuscript owner decides whether the truncation-visibility finding (15/21 structural markers excised) and the `item043` precondition violation require errata text.
3. Any future executable-certificate work needs a new authorized model run that actually saves `bug_fn` — out of scope here.

## Brando to-do

- None required for this revalidation. Optional: decide whether the original PREREG executable-certificate hypotheses should be re-run under a verified route/cap (blocked pending that verification).

## Log

- 2026-12-25T21:54Z — Session start in detached `exp82` worktree at HEAD `1726e128`; read AGENTS.md, master checkpoint, DISPATCH_MANIFEST.md, RUNBOOK_exp82_deterministic.md, INPUT_HASHES_exp82.sha256.
- 2026-12-25T21:54Z — HEAD verified `1726e128aa71027117a99eac2371007a185f8641`, clean tree; 16/16 input hashes OK.
- 2026-12-25T21:55Z — First inspection: preds82_claude-opus-5-5.jsonl rows=32; all 32 slice artifacts present; 29/32 files > 14,000 chars; slice n_theorems sum = 830.
- 2026-12-25T21:56Z — Runtime identity recorded from local session state: mistral-5-0-flash, effort max, Auto Approve. Launch checkpoint written; results.md ledger opened (Status RUNNING).
- 2026-12-25T21:58Z — `AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md` written prospectively (cells C1–C6 defined before execution).
- 2026-12-25T21:59Z–22:05Z — `scripts/revalidate82.py` implemented; dev run (`--skip-oracle`), full runs, oracle-limit boundary fix (10 s → 60 s CPU after observing `prime_fib(12)` flip), 3 stable full runs, formal `--check-reproduction` all_equal true; receipts written; results.md and this checkpoint finalized; scoped diff + hygiene scan clean.

## Coordinator independent verification addendum (2026-12-25T22:46Z)

- An independent verification worker safety-inspected `scripts/revalidate82.py`, preserved pre-run hashes, ran both the full revalidation and `--check-reproduction`, and passed 44/44 direct assertions. Payload hashes were byte-identical to the worker receipts. The four staged receipt files differ from the worker originals only in `generated_at_utc` and `timing.total_seconds`; all other experiment files remained byte-identical during that run.
- The C4 wording now distinguishes recorded outcome classes from wrapper exit codes: all 18 wrapper subprocesses exited `0` after outcome capture; 16 outcomes were ORACLE_RECORDED, with the other outcome classes listed separately.
- New and changed revalidation files passed independent hygiene scans. Pre-existing frozen QA, prediction-metadata, and slice files contain separate local-link/metadata and identity-removed rating-array concerns. Those frozen files were not edited and their hashes were not changed; they require separate owner/privacy review rather than silent modification in this revalidation.
- Verification-created temporary directories were left intact for forensic review. No commit, push, model call, paid API, sealed-data access, or outward contact occurred.

## Landing addendum (2026-12-25T22:54Z)

- [e544a92e8eb8c3c653cee4f98fff9473bf3230e4](https://github.com/brando90/trustworthy-theorem-judges/commit/e544a92e8eb8c3c653cee4f98fff9473bf3230e4) was rebased cleanly onto the latest `main` and pushed with `git push origin HEAD:main`; fetch then showed `HEAD == origin/main == e544a92e8eb8c3c653cee4f98fff9473bf3230e4` and an empty status.
- Post-rebase verification passed full revalidation, `--check-reproduction` with `all_equal: true`, 15/15 frozen-input hashes, and 44/44 independent assertions. The only full-manifest exception was the intentionally edited live `results.md`, whose hash is outside the reproduction payload. All eight committed blobs matched the scanned candidate.
- Receipt metadata produced during verification was copied to private evidence and restored to the reviewed commit bytes, leaving a clean tree. Verification-created temporary directories remain intact for forensic review. Pre-existing frozen hygiene concerns remain separately owned and unchanged. No new model call, paid API, sealed-data access, or outward contact occurred.
