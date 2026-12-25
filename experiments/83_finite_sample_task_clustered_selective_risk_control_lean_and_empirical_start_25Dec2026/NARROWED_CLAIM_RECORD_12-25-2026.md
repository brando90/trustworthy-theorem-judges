# Experiment 83 Narrowed-Claim Record (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/NARROWED_CLAIM_RECORD_12-25-2026.md>

**Date:** 12-25-2026
**Formal claim label:** **Lean-checked for five deterministic declarations; probability claim NOT PROVED**

## Verified scope
Lean 4.22.0 compiled the exact source `lean/ClusteredRiskControl.lean` and the independent checker returned `outcome: passed` for all five named declarations. The source SHA-256 is `075808f0f1a43ef8ee4edfdb61d5ebdb66104c6c787467a320b9b59da903ed04`; the toolchain pin is `leanprover/lean4:v4.22.0`.

| Declaration | Checker outcome | Axioms reported |
|---|---|---|
| `TrustworthyJudges.channel1_zero_false_alarms` | PASS | none |
| `TrustworthyJudges.channel2_reffree_zero_false_alarms` | PASS | none |
| `TrustworthyJudges.dual_channel_zero_false_alarms` | PASS | none |
| `TrustworthyJudges.cluster_sum_bounded` | PASS | `propext`, `Quot.sound` |
| `TrustworthyJudges.fixed_sequence_first_unsafe` | PASS | `propext`, `Quot.sound` |

Receipts: `results/lean_check83.json`, `results/lean_build83.txt`, and `results/lean_receipt_sha256.txt`. The checker reported Lean `4.22.0`, commit `ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05`, exit code 0, and no problems.

## Claims explicitly not established
- No declaration formalizes random variables, independence, identical distribution, a p-value, Hoeffding–Bentkus, fixed-sequence error control, or population-risk miscoverage.
- `cluster_sum_bounded` proves only a natural-number sum inequality. It does not prove a task-average bound or any probabilistic statement.
- `fixed_sequence_first_unsafe` proves only the existence of a first index satisfying two deterministic predicates under prefix closure. It does not prove family-wise error control.
- The three channel declarations concern separate witness-certification logic and are not evidence for selective risk control.
- No figure, table, script, or manuscript-facing text may call the probability bound “Theorem 1, Ours” or say that Lean proved finite-sample selective risk control.
- H83a and H83b remain empirical hypotheses evaluated by the deterministic Python protocol, not Lean-proved theorems.

## Historical Amendment 02 binary-only check is not a proof
Before the Amendment 02 panel computation, its floor-based Python Hoeffding–Bentkus calculation was checked at the binomial boundary by exact enumeration for `n = 1..30`, alpha in `{0.05, 0.10, 0.15, 0.25, 0.50}`, and delta in `{0.01, 0.05, 0.10}`: **450 checks, 0 violations**. The largest enumerated rejection probability was `0.09847709021836118` at `n = 22`, `alpha = 0.10`, `delta = 0.10`, below that delta. This is **numerically checked**, not Lean-checked or a proof for arbitrary bounded task losses.

## Reproduction
From the Experiment 83 folder, the direct build command is:

```bash
elan run leanprover/lean4:v4.22.0 lean lean/ClusteredRiskControl.lean
```

The declaration-level checker command and its complete JSON output are preserved in `results/lean_check83.json`; the direct build output is in `results/lean_build83.txt`. `scripts/reproduce_exp83.py` reruns the numerical artifacts byte-identically; the direct Lean command above separately rechecks the pinned source without changing the default system toolchain.

## Amendment 03 ceiling correction and remaining claim boundary

Independent review and exact coordinator enumeration showed that Amendment 02's floor rule is anti-conservative for fractional task losses. In the recorded `{0,0.95}` family with `n=25`, `alpha=0.15`, and mean `0.151`, floor rejection probability is `0.07556639978421677`, exceeding `delta=0.05` and the H83a `0.07` tolerance. The earlier 450 binary checks could not detect this fractional-loss failure.

Amendment 03 uses the published Learn-then-Test Proposition 1 Equation 6 ceiling rule. The corrected suite passes the original 450 binary cases and 7,920 exact two-point fractional-family cases with zero violations; the worst fractional excess over delta is `-0.0027182394694766415`. These are numerical checks, not a proof for arbitrary bounded losses or dependent fixed-panel samples. The exact counterexample and fractional receipt are `results/hb_floor_counterexample83.json` and `results/pvalue_fractional_check83.json`.

The ceiling formula's published validity requires independent bounded losses. Real calibration tasks are sampled without replacement from fixed panels, so this record does not establish that assumption, population-risk control, or original-protocol closure. Post-run H83a is only an unconditional numerical PASS: `10/12` pairs have zero selections, and Exp50 alpha `0.15` has conditional `11/120 = 0.091667`, above `0.07`. No practical or selected-split risk-control claim is made. H83b remains a post-run FAIL at `1/4` panels, and the original hypotheses remain not evaluable as written.
