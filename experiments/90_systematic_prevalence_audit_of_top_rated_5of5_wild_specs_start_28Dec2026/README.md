# Experiment 90 — Systematic Prevalence Audit of All 58 Unanimous-5/5 Top-Rated Wild Specifications

**Date:** 12-28-2026
**Status:** COMPLETE (`116/116` Phase-1 calls valid, `10/10` new Lean 4.22.0 declarations verified with standard/empty axioms, `$0.00` extra spend)
**Pre-registration:** [`PREREG.md`](PREREG.md) (committed at [`c444f4de`](https://github.com/brando90/trustworthy-theorem-judges/commit/c444f4de) prior to any Phase-1 model call)

## Goal alignment

Tests Brando's core project goal — making AI-written formal specifications trustworthy — by replacing Experiment 89's `N = 1` top-rated case study with an exhaustive, zero-truncation, dual-family + Lean 4.22.0 obligation audit across all `58/58` unanimous-`5/5` wild specifications (`19` tasks, `150` individual `5/5` human ratings) in the canonical `254`-rating freeze.

## Replay commands

```bash
python3 experiments/90_systematic_prevalence_audit_of_top_rated_5of5_wild_specs_start_28Dec2026/scripts/build_manifest90.py
python3 experiments/90_systematic_prevalence_audit_of_top_rated_5of5_wild_specs_start_28Dec2026/scripts/verify_and_analyze90.py
python3 -m unittest experiments/90_systematic_prevalence_audit_of_top_rated_5of5_wild_specs_start_28Dec2026/tests/test_exp90.py
```
