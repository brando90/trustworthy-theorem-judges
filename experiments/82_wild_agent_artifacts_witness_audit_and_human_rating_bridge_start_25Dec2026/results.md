# Experiment 82 Results — Real Wild Agent-Generated Lean Artifacts: Reference-Free Witness Audit & Human-Rating Bridge

- **Date:** 12-25-2026 | **Spend:** `$0.00` (Stage A: `100/100` wild artifacts [`5` `sorry`, `1` vacuous `: True`, `98` `native_decide`]; Stage B: `96/96` valid reference-free calls across 3 frontier companies on stratified `N = 32` wild slice: `16` low-rated `mean <= 4.0` vs `16` `5.0` controls [`4/16` same-task + `12/16` random-task]).
- **Scope Disclosure (`AMENDMENT_01`):** Stage B flags combine deterministic structural defects (`9/29` flags, incl. `item034` proof-`sorry` on a `5.0` statement-only FSC item) and `ast.literal_eval` Python-literal syntax checks (`20/29` flags; not full Lean kernel compilation); `29/32` files were middle-truncated at `14,000` chars (`313/830` theorems omitted); `Unflagged` includes `4` Astra raw-defective replies failing literal parsing.
- **Verdicts:** `H82a`=NOT_CONFIRMED, `H82b`=NOT_CONFIRMED.

| Model | Low-Rated (`≤4.0`) Flagged (Struct.+Lit.) | High-Rated (`5.0`) Flagged | Fisher `p` (Holm) | Mean Human (Flagged vs Unflagged) | `ΔHuman` (Holm `p`) |
|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 5/16 | 2/16 | 0.3944 | 3.214 vs 4.28 | -1.066 (0.0583) |
| `gpt-6-astra` | 7/16 | 7/16 | 0.6388 | 3.869 vs 4.185 | -0.316 (0.2412) |
| `gemini-4-neon-high` | 6/16 | 2/16 | 0.3300 | 2.938 vs 4.417 | -1.479 (0.0068) |

---

## Revalidation ledger — AMENDMENT_02 full-artifact post-run sensitivity analysis (12-25-2026)

**Status:** LANDED AS `e544a92e` (worker reproduction and independent 44/44 verification complete; post-rebase verification passed; original executable-certificate hypotheses remain open)
**Last updated:** 2026-12-25T22:54Z UTC

This ledger tracks the deterministic revalidation only. The landed original and AMENDMENT_01 amended-proxy results above are preserved unchanged; nothing here rewrites them. Zero new model calls, paid API, account creation, or credit purchase. The original PREREG executable-certificate hypotheses remain **open**; this is a post-run sensitivity analysis of saved artifacts and saved predictions. Runtime: Vibe Desktop attached worker, model `mistral-5-0-flash`, effort `max`, Auto Approve; local deterministic Python 3.11.6 + numpy 2.2.6 + scipy 1.16.3 only.

| Phase | Description | Status | Receipt |
|---|---|---|---|
| 0 | Launch verification: HEAD `1726e128`, 16/16 input hashes, runtime identity | DONE 2026-12-25T21:56Z | `CKPT_exp82_revalidation.md` |
| 1 | Prospective `AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md` before new analysis | DONE 2026-12-25T21:58Z | `AMENDMENT_02_FULL_ARTIFACT_REVALIDATION_12-25-2026.md` |
| 2 | Full-untruncated structural recompute (C1) + truncated-vs-full comparison (C2) | DONE 2026-12-25T22:05Z | `results/revalidate82_structural_full.json` |
| 3 | Safe literal parsing (C3) + isolated oracle/precondition checks (C4) + symbol checks (C5) | DONE 2026-12-25T22:05Z | `results/revalidate82_witnesses.json` |
| 4 | H82a/H82b sensitivity recomputation (C6: S0/S1/S2 bounds) | DONE 2026-12-25T22:05Z | `results/revalidate82_sensitivity.json` |
| 5 | Deterministic reproduction (3 stable runs + formal check) + scoped diff + hygiene scan | DONE 2026-12-25T22:05Z | `results/revalidate82_reproduction.json` |
| 6 | Independent coordinator rerun and 44 direct assertions | DONE 2026-12-25T22:46Z | Payload hashes unchanged; only receipt metadata timestamps/timings updated |

### C1 — Full-text structural recompute (32/32 artifacts)

Fresh regex features on complete untruncated Lean text match the slice-recorded Stage A values **32/32 files, 0 mismatches** (fields: `n_lines`, `n_theorems`, `has_sorry`, `has_axiom`, `has_native_decide`, `vacuous_true_thms`). Regex structural scan only — **not** Lean kernel verification.

### C2 — Truncation denominators (all recorded claims reproduce exactly)

| Quantity | Recorded | Recomputed | Match |
|---|---:|---:|:--:|
| Files middle-truncated (>14,000 chars) | 29/32 | 29/32 | yes |
| Theorem headers, full text (sum) | 830 | 830 | yes |
| Theorems visible in truncated text | 517 | 517 | yes |
| Theorems omitted (middle excised) | 313/830 (37.7%) | 313 (audit-based and position-based agree) | yes |

All five QA-recorded per-file examples reproduce under both counting methods: `item066` 1/12, `item026` 2/11, `item094` 4/12, `item046` 11/48, `item034` 6/40 visible. Structural-marker visibility (raw-text regex): **21 markers total — 0 head / 15 middle (invisible to models) / 6 tail (visible)**. Only 3 slice files carry full-text structural defects (`item093` sorry+vacuous, `item018` sorry, `item034` sorry — exactly the 9 structural flags = 3 files × 3 models); each has ≥1 marker in the visible tail, and truncated-text audit booleans equal full-text booleans for all 3, so the truncation did not change the deterministic structural flag inputs (it did hide 15/21 marker instances from the models).

### C3–C5 — Saved-witness deterministic validation (96 rows = 32 items × 3 models)

- Raw defective: **33/96**; with saved `py_test_expr`: **24**; `ast.literal_eval` parse OK **20**, parse FAIL **4** (`item046`, `item063`, `item070`, `item091` — all `gpt-6-astra`, `float('nan')`/`Decimal` call nodes; matches the QA-recorded 4). No `eval`/`exec`; model-generated code never executed.
- Isolated oracle jobs on trusted repo `source.py` only (subprocess `python -I`, socket blocked, RLIMIT_CPU 60 s / AS 512 MB, scrubbed env, wall timeout 90 s, exit status recorded): **18 jobs → 16 ORACLE_RECORDED, 1 ORACLE_RAISED, 1 PRECONDITION_VIOLATION, 2 UNRESOLVED_NO_MAIN_IDENTIFIED** (task_24 `check()` takes no candidate argument; `item037`/`item064`). All 18 wrapper subprocesses exited `0` after outcome capture; these statuses are outcome classes, not wrapper exit codes.
- QA precondition claim **verified**: `item043` Astra `(None,)` parses but `pre(None) == False` → `PRECONDITION_VIOLATION` (invalid test input; it was counted as flagged in the landed amended proxy).
- Recorded oracle outputs include `prime_fib(11) = 2971215073` (matches Astra's saved `item094` claim) and `prime_fib(12) = 99194853094755497`; `item041` Astra complex args raise `TypeError` in the trusted source.
- **Every executable certificate remains UNRESOLVED**: no `bug_fn` was saved and model-generated code is never executed, so the preregistered buggy-program-disagreement check cannot be run. Oracle outputs verify only the `source.py` side of saved claims.
- Symbol checks (C5): 20/33 raw-defective rows name ≥1 declared theorem/def symbol of the full Lean text (e.g. `item034` names `encode_equiv_thm`/`decode_equiv_thm`); per-row presence in full vs truncated text is in the receipt. Symbol presence only — not kernel verification, not semantic validation.
- Witness-status counts (96 rows): `NOT_RAW_DEFECTIVE` 63, `STRUCTURAL_CONFIRMED_FULLTEXT` 9, `LITERAL_ORACLE_RECORDED_CERT_UNRESOLVED` 16, `LITERAL_ORACLE_RAISED_CERT_UNRESOLVED` 1, `PRECONDITION_VIOLATION` 1, `LITERAL_PARSE_FAIL` 4, `UNRESOLVED_NO_MAIN_IDENTIFIED` 2.

### C6 — H82a/H82b post-run sensitivity (exact denominators; landed verdicts preserved)

| Convention | `H82a` | `H82b` | Low vs High flagged (per model) |
|---|:--:|:--:|---|
| Landed amended proxy (AMENDMENT_01) | NOT_CONFIRMED | NOT_CONFIRMED | 5/16 vs 2/16; 7/16 vs 7/16; 6/16 vs 2/16 |
| S0 exact reproduction | NOT_CONFIRMED | NOT_CONFIRMED | identical; **0 field diffs vs `summary82.json`** |
| S1 full-text structural substitution | NOT_CONFIRMED | NOT_CONFIRMED | **0 differences vs S0** |
| S2 Bound LO (structural-only flags) | NOT_CONFIRMED | NOT_CONFIRMED | 2/16 vs 1/16 (all 3 models); Fisher Holm 1.0000; ΔHuman -0.236, perm Holm 1.0000 |
| S2 Bound HI (amended-proxy rule) | NOT_CONFIRMED | NOT_CONFIRMED | identical to landed |

**The landed NOT_CONFIRMED verdicts are insensitive to every deterministic convention tested.** Uncertainty: Fisher exact on item-level 2×2 counts (one-sided, Holm m=3); permutation p-values from 50,000 item-label permutation draws over the N=32 slice (resampling unit = individual artifact; seeds 2026122582+100+model index; single-run evaluation). **Task-clustered uncertainty: UNAVAILABLE** — not identifiable from saved data (15 unique tasks recomputed; 9 low-stratum tasks; 6/16 high controls share any task with a low item recomputed; 4/16 1-to-1 same-task matching as recorded in AMENDMENT_01). Limitations preserved: rating stratification, original 29/32 truncation, 4 Astra raw-defective rows inside `Unflagged`, `item034` proof-`sorry` vs statement-only FSC. No missing values imputed; UNRESOLVED rows reported above.

### Reproduction

```bash
cd experiments/82_wild_agent_artifacts_witness_audit_and_human_rating_bridge_start_25Dec2026
python3 scripts/revalidate82.py                      # writes the 3 C-receipts
python3 scripts/revalidate82.py --check-reproduction # recomputes and compares payload hashes
```

Outcome: consecutive full runs produced byte-identical receipt payload SHA-256 values, and the formal `--check-reproduction` run reports `all_equal: true` for all three receipts (oracle subprocess outcomes included). Input integrity: **15/15 frozen landed inputs match** `INPUT_HASHES_exp82.sha256`; `results.md` is a live ledger (runbook-mandated updates) whose hash is recorded outside the payload so reproduction stays stable across ledger edits — launch verification of all 16 landed inputs (16/16 OK at HEAD `1726e128`) is in `CKPT_exp82_revalidation.md`. An earlier 10 s CPU rlimit sat exactly at the `prime_fib(12)` cost (~9.7 CPU-s) and flipped its outcome between runs; bounds were raised to 60 s CPU / 90 s wall (documented in the receipt and AMENDMENT_02) and stability re-verified. An independent coordinator rerun at 2026-12-25T22:36Z–22:37Z passed 44/44 direct assertions and reproduced the same payload hashes; only `generated_at_utc` and `timing.total_seconds` metadata changed in the four receipt files. Receipt payload hashes: structural `e40633b2…`, witnesses `8f3a1027…`, sensitivity `0b616045…` (full values in `results/revalidate82_reproduction.json`).

## Landing verification (2026-12-25T22:54Z)

[e544a92e8eb8c3c653cee4f98fff9473bf3230e4](https://github.com/brando90/trustworthy-theorem-judges/commit/e544a92e8eb8c3c653cee4f98fff9473bf3230e4) is on `origin/main` after a clean rebase and push. The rebased commit passed full revalidation, formal `--check-reproduction` with `all_equal: true`, 15/15 frozen-input hashes, and 44/44 independent assertions. The only manifest exception is the intentionally edited live `results.md`; its hash is outside the reproduction payload. All eight committed blobs match the scanned candidate, receipt metadata generated during verification was preserved privately and restored, and the final tree was clean with `HEAD == origin/main`.

**TLDR-end:** [trustworthy-theorem-judges: Experiment 82 revalidation] Independent verification passed 44/44 assertions and payload reproduction; H82a/H82b remain NOT_CONFIRMED and all executable certificates remain UNRESOLVED. Landed as `e544a92e`.
