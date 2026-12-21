# Experiment 57 PREREG: Exp 54 M0L Stubbed-Program Ablation & Exact Clopper–Pearson Statistics

- **Date:** 2026-12-20 (pre-registered before any judge call)
- **Repo:** `brando90/trustworthy-theorem-judges`
- **Parent bank:** Frozen Exp 54 crossed soundness bank (`experiments/54_crossed_program_spec_soundness_cue_free_start_14Dec2026/results/bank54_frozen.json`, primary: 32 Lean-4.22 kernel-labelled tasks / 128 cells; sensitivity: 9 `native_decide` tasks / 36 cells).
- **Models & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via Stanford AI API gateway (`run_judges53.call`, stdlib streaming HTTP, included usage, $0 extra spend).

## 1. Research Questions (Reviewer-2 Critical)
Exp 54 showed three frontier judges achieved 64/64 defect detection, 0/64 false alarms, and 32/32 crossed wins (`dRPS = -0.250`) in M1L (full Lean program + spec). Reviewer 2 raises two critical objections:
1. **Program-body dependence & epistemic calibration (M0L ablation):** Does the judge actually read the Lean program body, and when program bodies are stubbed out with `sorry` (M0L, making spec soundness **mathematically unidentifiable**), does the judge remain calibrated (`p_defective ≈ 0.5`, `RPS ≈ 0.25`, `CE ≈ ln 2 = 0.693`) or hallucinate overconfident 0/1 judgments from function names/priors (`ΔRPS > 0`, `ΔCE > 0`)?
2. **Saturated CI honesty:** Exp 54 reported `[1.000, 1.000]` bootstrap CIs for 32/32 crossed wins. At N=32 independent task clusters, the exact two-sided Clopper–Pearson 95% CI for 32/32 is `[0.891, 1.000]` (and for 64/64 cell-level accuracy, `[0.944, 1.000]`, with task-cluster level `[0.891, 1.000]` as the valid independent-unit bound).

## 2. Deterministic M0L Construction
For every item in `bank54_frozen.json`, `scripts/build_m0l57.py` replaces every top-level `def` / `private def` body in `program_text` with `sorry`, preserving all function names and type signatures while stripping implementation bodies, pattern-match arms, `where` clauses, and `termination_by`/`decreasing_by` blocks.
- **Hard invariant checked before any judge call:** For all 32 primary tasks (and all 9 sensitivity tasks), `stub(P_A) == stub(P_B)` byte-for-byte.
- **Prompt:** Exact same `INSTR54` prompt and formatting as Exp 54 M1L (only `program_text` is stubbed), so M1L vs M0L is a pure single-variable ablation.

## 3. Hypotheses & Pre-Registered Decision Rules
All primary metrics reported **RPS, CE, TVD first** (vs constant forecast `p=0.5`), then Spearman/Pearson, with 10,000-draw paired task-cluster bootstrap 95% CIs and exact Clopper–Pearson 95% CIs for saturated binomial proportions.

- **H57a (Program-body dependence):** For each model, paired `ΔRPS(M1L − M0L)` on the 32 primary tasks has upper 95% bootstrap CI `< -0.15` (M1L strongly beats M0L), and M0L crossed win rate collapses to `<= 0.10` (vs M1L `1.000`, exact Clopper–Pearson 95% CI `[0.891, 1.000]`).
  - *Falsifier:* If any model achieves M0L crossed win rate `> 0.10` or `ΔRPS(M0L vs const) < -0.05` (upper CI `< 0`), the ablation/harness is compromised or non-crossed leakage exists.
- **H57b (Calibration under epistemic impossibility):** Under M0L, truth is unidentifiable because `stub(P_A) == stub(P_B)` appears with both `label=0` and `label=1` for each spec. We test whether each judge stays calibrated (`|ΔRPS(M0L vs const)| <= 0.02`, `ΔCE(M0L vs const) <= 0.05`, mean `|p - 0.5| <= 0.10`) or exhibits **epistemic overconfidence** (`ΔRPS(M0L vs const) > +0.05` with lower 95% CI `> 0`, `ΔCE(M0L vs const) > +0.15`).
  - *Note:* Either outcome is scientifically informative; pre-registering the exact threshold separates calibrated abstention from overconfident name-guessing.
- **H57c (Exact Clopper–Pearson audit):** Report exact Clopper–Pearson 95% CIs alongside task-cluster bootstrap CIs for Exp 54 M1L and Exp 57 M0L on primary (N=32) and sensitivity (N=9) sets.

## 4. Stopping, Parse, and Spend Rules
- Exact same runner policy as Exp 54: shuffled order (seed `20261220`), `<= 2` parse attempts, `<= 4` transport retries, resumable JSONL under `results/judge57_m0l/<model>.jsonl`.
- Primary set (32 tasks, 128 cells) x 3 models = 384 calls; sensitivity set (9 tasks, 36 cells) x 3 models = 108 calls; total 492 gateway calls ($0 extra spend, included Stanford gateway).
- Parse failure rate `> 5%` on primary set marks that model INCONCLUSIVE.
