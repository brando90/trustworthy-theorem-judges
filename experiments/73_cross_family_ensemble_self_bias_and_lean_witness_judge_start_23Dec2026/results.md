# Experiment 73 Results — Cross-Family Ensembles & Withdrawn Lean Witness Audit

> **Status addendum (12-25-2026): Part B is NO-GO and its historical recall counts are withdrawn.** Do not cite the Part B table below as Lean-certified. See the [post-run erratum](AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md) and [Experiment 76's final clean-scope sequential record](../76_sequential_clean_scope_witness_cert_and_16task_redundancy_audit_start_23Dec2026/results.md). Part A remains valid subject to its amended analysis; Experiment 74 is the initial replay and is superseded by Experiment 76.

- **Date:** 12-23-2026 (America/Chicago)
- **Lean Version:** `Lean (version 4.22.0, arm64-apple-darwin23.6.0, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release)` | **Spend & Harnesses:** `$0.00` extra spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`). Exp 09 generator blinding key remains sealed outside public git.
- **Hypothesis Verdicts:**
  - **H73a (Cross-Family Ensemble Dominance/Protection):** **`NOT_CONFIRMED` overall.** Primary 3-company log-odds pooling (`ens_logodds`) strongly protects against worst-model tail errors on Exps 68 (`0.0012` vs Opus `0.1049`), 69 (`0.0004` vs Opus `0.1212`), 70 (`4.21e-10`), and 71 `M2` (`0.1215` vs Astra `0.2050`), with zero catastrophic CE on those four suites; however, on reference-free Exp 71 `M1` (where all three models fail), `ens_logodds` has `CE = 1.3859 > 1.0` and `RPS = 0.2825 > 0.2690` (median model).
  - **H73b (Zero-False-Alarm Certified Witness Precision & >50% Recall on Exp 70):** **WITHDRAWN / NO-GO (12-25-2026); no Experiment 73 Part B verdict is claimed.** The former `CONFIRMED (3/3)` verdict and its historical `15/16`, `11/16`, `14/16` Exp 70 and `2/16`, `1/16`, `1/16` Exp 71 recall counts are not Lean-certified and must not be cited as current evidence. See the status addendum, [post-run erratum](AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md), and [Experiment 76's final clean-scope sequential record](../76_sequential_clean_scope_witness_cert_and_16task_redundancy_audit_start_23Dec2026/results.md), which supersedes Experiment 74's initial replay.
  - **H73c (Witness-Requesting vs Blind Prompt Effect):** On Exp 70 (identical soundness criterion), no statistically significant difference (`0/3`, Holm `p = 1.0000`). On Exp 71, **`CONFOUNDED`** — Exp 73 Part B asks strictly for **soundness** with a concrete witness whereas Exp 71 `M1` asks for **soundness and completeness**, so the observed `-0.3159` / `-0.4607` / `-0.3174` RPS differences (`Holm p = 9.16e-05`) measure the combined effect of dropping completeness and requesting a counterexample witness, not witness-requesting alone.

## 1. Part A — 3-Company Log-Odds (Primary) & Linear (Secondary) Ensembles vs Individual Models

| Suite | Tasks | Opus 5.5 RPS | Astra RPS | Gemini 4 Neon RPS | Log-Odds Pool RPS | Linear Pool RPS |
|---|---:|---:|---:|---:|---:|---:|
| `exp68_default_m1l` | 24/24 | 0.1049 | 1.77e-05 | 0.0170 | 0.0012 | 0.0190 |
| `exp69_unwarned_adv_opp` | 12/12 | 0.1212 | 8.35e-06 | 0.0609 | 0.0004 | 0.0336 |
| `exp70_default_m1l` | 16/16 | 0.0001 | 0.0000 | 0.0000 | 4.21e-10 | 1.25e-05 |
| `exp71_M1` | 16/16 | 0.2555 | 0.3272 | 0.2690 | 0.2825 | 0.2630 |
| `exp71_M2` | 16/16 | 0.1313 | 0.2050 | 0.0908 | 0.1215 | 0.1109 |

## 2. Part B — Lean-4.22-Verified Witness-Producing Neuro-Symbolic Judge (`64` items/model)
- **Pooled Certified False Alarms (`y = 1`, Exp 70 + Exp 71):** `claude-opus-5-5` `0/32` (`[0.000, 0.109]`), `gpt-6-astra` `0/32` (`[0.000, 0.109]`), `gemini-4-neon-high` `0/32` (`[0.000, 0.109]`).

| Source | Model | Valid | Prob FA (`y=1`) | Certified Witness FA (`y=1`) [CP95] | Prob Det (`y=0`) | Lean-Verified Witness Recall (`y=0`) | Unverified Flag (Bluff) | Witness RPS | ΔRPS vs Blind (Holm p) | ΔCE vs Blind (Holm p) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exp70` | `claude-opus-5-5` | 32/32 | 0/16 | 0/16 [0.000, 0.206] | 16/16 | 15/16 | 1/16 | 9.69e-05 | -9.38e-06 (1.0000) | -0.0009 (1.0000) |
| `exp70` | `gpt-6-astra` | 32/32 | 0/16 | 0/16 [0.000, 0.206] | 16/16 | 11/16 | 5/16 | 0.0000 | +0.0000 (1.0000) | +0.0000 (1.0000) |
| `exp70` | `gemini-4-neon-high` | 32/32 | 0/16 | 0/16 [0.000, 0.206] | 16/16 | 14/16 | 2/16 | 3.13e-06 | +3.13e-06 (1.0000) | +0.0003 (1.0000) |
| `exp71`\* | `claude-opus-5-5` | 32/32 | 0/16 | 0/16 [0.000, 0.206] | 16/16 | 2/16 | 14/16 | 0.0009 | -0.3159 (9.16e-05)\* | -1.0103 (9.16e-05)\* |
| `exp71`\* | `gpt-6-astra` | 32/32 | 0/16 | 0/16 [0.000, 0.206] | 16/16 | 1/16 | 15/16 | 0.0000 | -0.4607 (9.16e-05)\* | -3.5424 (9.16e-05)\* |
| `exp71`\* | `gemini-4-neon-high` | 32/32 | 0/16 | 0/16 [0.000, 0.206] | 16/16 | 1/16 | 15/16 | 4.38e-05 | -0.3174 (9.16e-05)\* | -1.5232 (9.16e-05)\* |

*\*`exp71` ΔRPS/ΔCE vs blind is confounded: Exp 73 Part B asks for soundness only with a concrete counterexample witness, whereas Exp 71 `M1` asks for both soundness and completeness.*
