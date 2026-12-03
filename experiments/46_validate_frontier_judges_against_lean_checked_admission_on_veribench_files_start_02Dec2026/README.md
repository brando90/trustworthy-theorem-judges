# Exp 46: frontier judges vs Lean-checked admission on VeriBench files (12-02-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/README.md>

**TLDR:** Pre-registered ([PREREG.md](PREREG.md)) test of whether frontier judges reading a VeriBench Lean file can forecast what Lean 4.22 + Mathlib will say about it (compile + kernel axiom audit), on 330 constructed files (Exp 23 Set A) and 160 fresh natural files on 80 new tasks (Set B). Status: RUNNING; results in `results.md` when done. Open-weight comparison on the same items: Exp 47.

Pipeline (`scripts/`, run from this folder on skampere1): `build_items.py` -> `generate.py` (Set B) -> `lean_check.py A|B` -> `judge.py all` -> `analyze.py`.
