# Experiment 91 — Complete 100/100 Wild VeriBench Specification Audit & Lean 4.22.0 Defect Ground Truth

**Date:** 12-29-2026
**Pre-registration:** [`PREREG.md`](PREREG.md) (frozen on `origin/main` at commit `c4d03721` before any Phase-1 call)
**Target:** Complete the canonical `254`-rating wild VeriBench cohort (`100/100` files, `25/25` tasks) by auditing all `42/100` complementary non-unanimous-`5/5` files (`14` tasks, `104` ratings) with the exact same zero-truncation dual-family full-file protocol (`claude-opus-5-5` `high` + `gpt-6-astra` `high` with verified `0`-tool JSON telemetry) and Phase-2 deterministic Core Lean 4.22.0 verification used in Experiment 90 (`58/100` unanimous-`5/5` files).

## Files

- `PREREG.md` — Frozen pre-registration (commit `c4d03721`), ready-to-paste anonymous OSF/AsPredicted draft, and ICML 2027 form answer.
- `scripts/build_manifest91.py` — Builds SHA-256-pinned `results/manifest42.json` (`126/126` hashes) and `results/manifest100.json` (`300/300` hashes + corrected static `sorry`/`native_decide` telemetry).
- `scripts/run_screen91.py` — Runs Phase-1 dual-family zero-truncation screening (`84` new calls -> `200` pooled calls across `100` files).
- `scripts/verify_and_analyze91.py` — Runs Phase-2 standalone Core Lean 4.22.0 checks + Phase-3 pre-registered `m = 4` Holm-adjusted analysis across all `100` files, builds `results/summary91.json`, `results.md`, vector figure, and Mega Tech Report fragment.
- `lean/` — Standalone Core Lean 4.22.0 proofs (zero Mathlib, zero `sorry`, standard/empty axioms only).
- `tests/test_exp91.py` — Deterministic unit tests verifying hashes, denominators, Lean compilation, and exact statistics.
