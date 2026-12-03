# Feasibility audit of Lean-checked outcomes as a second validation target for VeriBench judges

**Doc link:** `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/README.md`

**Status:** Completed 12-02-2026 (`no model, python on skampere1`, `Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `$0.00` spend, `0` model calls). **Diagnostic feasibility audit, not confirmation** (`no DT`, static scans vs Lean-checked proofs explicitly separated).

**TLDR:** Pre-registered verdict **`FEASIBLE WITH TARGETED DATA PULL & LOCAL MATHLIB CACHE — STATIC FLAGS NEAR-SATURATED (diagnostic)`** (`H1 = TRUE`, `H2 = TRUE`, `H3 = TRUE`):
- **Local readiness & overlap:** **`25/25`** rated Experiment 09 tasks have Lean `4.22.0`-checked, `sorry`-free, standard-axiom gold specifications (`1,086` theorems in `ACCEPTANCE_10-12-2026.md`), whereas **`0/100`** rated candidate files have committed kernel `collectAxioms` or `Target B` directional entailment (`candidate => gold`) labels locally (`main_rating_task/.lake/` unbuilt on `skampere1`; `/lfs/skampere1/0/brando9/veribench` is at `04c9d7143f`, predating `Exp 171` `389c296d57` and `Exp 175` `f2c6e4cecd`). **`8/25` (`32/100` rated items)** overlap by exact `task_id` with `VB256` (`Exp 175`'s `1,024` Lean-checked runs), while **`0/100`** candidate `SHA-256`s overlap with `TinyVeriBench-256`.
- **Static flags are near-saturated on native frontier outputs:** **`95/100`** rated Experiment 09 outputs are statically `sorry`/`admit`-free (`100/100` `axiom`-free, `85/100` pass all `6` static Experiment 23 checks), so `static_gate6_cohort_ordinal` scores `RPS = 0.0805 [0.0513, 0.1122]`—worse than `foldwise_set_aware_constant` (`0.0708`, `dRPS = +0.0097 [-0.0008, +0.0300]`) and decisively beaten by `FG8_3fam_struct` (`0.0329`) and `candidate-fsc-v1` (`0.0424`).
- **Actionable next steps:** [results.md](results.md) specifies the exact 4-line `git worktree` data pull + `/tmp` Mathlib `v4.22.0` cache build and ranks four follow-on experiments (`[p 10/10]` `Exp 175` countermodel triangulation $\to$ `[p 9/10]` `100`-item `collectAxioms` audit $\to$ `[p 8/10]` `3`-condition hybrid ablation $\to$ `[p 6/10]` `Target C` bounded-search forecaster).

## Files

| Path | Description |
| --- | --- |
| [PREREG.md](PREREG.md) | Dated pre-registration written before tests, scripts, or results (`H1..H3`, `12` SHA-256 pins, pass/fail rule). |
| [results.md](results.md) | Full audit report, `6`-corpus inventory, static-gate `RPS`/`CE`/`TVD` table, exact data-pull commands, ranked `[p N/10]` designs, and source-file appendix. |
| [scripts/run_exp44_lean_audit.py](scripts/run_exp44_lean_audit.py) | Deterministic cross-corpus inventory, static Lean gate scanner, overlap verifier, `5`-fold OOF evaluator, and plotter (`ax.grid(True)`). |
| [tests/test_exp44_lean_audit.py](tests/test_exp44_lean_audit.py) | `2` unit tests covering static gate controls (`sorry`, `axiom`, comments, vacuity, shadowing) and denominator/SHA-256 checks. |
| [results/exp44_lean_audit_12-02-2026.json](results/exp44_lean_audit_12-02-2026.json) | Machine-readable inventory, overlaps, distributional evaluation, data-pull spec, and ranked design. |
| [results/exp44_corpus_inventory_12-02-2026.csv](results/exp44_corpus_inventory_12-02-2026.csv) | Summary table across `Exp09_New100`, `Exp01_Old75`, `VB256`, `Exp 175`, `TinyVeriBench-256`, and `Slim 41`. |
| [results/exp44_exp09_25tasks_overlap_and_flags_12-02-2026.csv](results/exp44_exp09_25tasks_overlap_and_flags_12-02-2026.csv) | Task-by-task (`task_01..task_25`) theorem counts, `VB256`/`TinyVB256` overlap, and candidate flag counts. |
| [results/exp44_static_gate_vs_human_12-02-2026.csv](results/exp44_static_gate_vs_human_12-02-2026.csv) | `RPS`, `CE`, `TVD`, `dRPS`, `Spearman`, and `Pearson` comparing static gate flags against constant and frontier judges. |
| [results/fig_exp44_lean_audit.png](results/fig_exp44_lean_audit.png) | Two-panel readiness coverage & `RPS` forest plot (`ax.grid(True)`). |
