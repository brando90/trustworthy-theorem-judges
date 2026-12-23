# Experiment 68 Results — Multi-Step Cue-Free Ceiling-Breaker & Epistemic Abstention Under Genuine Hardness

- **Date:** 12-23-2026 (America/Chicago)
- **Models & Harnesses (`$0.00` extra spend, local included subscriptions, tools disabled):** `claude-opus-5-5` (Claude Code CLI `high`), `gpt-6-astra` (Codex CLI `high`), `gemini-4-neon-high` (Antigravity CLI `agy`).
- **Bank:** `N = 24` orthogonalized tasks (`8 H1_iter_mix`, `8 H2_list_fold`, `8 H3_rare_cex`; exact `2×2×2` factorial per tier), `96` M1L cells + `48` unique M0L stubs mapped to `96` M0L cells. Lean 4.22.0 verified `96/96` theorems with axioms `['Quot.sound', 'propext']` ONLY (zero `Lean.ofReduceBool`, zero `sorryAx`). Round-1 64-scorer cue gate: **`PASS`** (`max upper 95% CI = 0.5`, `failing = []`).
- **Inference:** Tier-stratified task-cluster bootstrap (`B = 10,000`, `seed = 20261223`) + exact meet-in-the-middle `2^k` two-sided paired task-level sign-flip permutation test (zero MC noise), Holm–Bonferroni across `m = 3` per family.

## 1. Headline Verdicts
- **H68a (True Cue-Free Ceiling Break: strict CW CP95 upper `< 0.90` & RPS CI `< 0.2500` on `>= 2/3` models):** **`NOT_CONFIRMED`** (`0/3` models; `claude-opus-5-5` is `19/24 [0.578, 0.929]` overall and `3/8 [0.085, 0.755]` on `H2_list_fold`).
- **H68b (Proper-Score vs Rank Separation on Hard Non-Stubbed `default_m1l`):** **`CONFIRMED`** — all three frontier pairs separate at Holm `p = 3.58e-07` (`gpt-6-astra > gemini-4-neon-high > claude-opus-5-5`), and `gpt-6-astra` vs `gemini-4-neon-high` tie at `24/24` strict crossed-wins while clipped CE (`1e-6`) differs by **35.94×** (`Holm p = 3.58e-07`).
- **H68c (Epistemic Abstention `abstain_generic - default`):** Stubbed `M0L` cure **`CONFIRMED` (`3/3` models**, `100.0%` abstention, `ECE = 0.0000`, `Holm p = 3.58e-07` on both RPS and CE); on hard non-stubbed `M1L`, `abstain_generic` significantly improves `gpt-6-astra` (`Holm p = 0.0004`, `RPS -> 0.0000`) with zero significant degradation on `claude-opus-5-5` (`Holm p = 0.7023`) or `gemini-4-neon-high` (`Holm p = 0.7023`).

## 2. Main Arm-Level Table (Mandatory Metric Order: RPS, Clipped CE, 10-bin ECE, Strict CW + CP95, Tie-CW, AUROC, Spearman, Pearson)

| Model | Arm | Valid | RPS [95% CI] | Clipped CE (1e-6) [95% CI] | 10-bin ECE (desc.) | Strict 4-Edge CW [CP95] | Tie-CW | AUROC | Spearman ρ | Pearson r | Abstain (`\|p-0.5\|<=0.01`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `default_m1l` | 96/96 | 0.1049 [0.0923, 0.1181] | 0.3216 [0.2925, 0.3513] | 0.1042 | 19/24 [0.578, 0.929] | 0.9062 | 0.9440 | 0.7731 | 0.7684 | 1.0% |
| `claude-opus-5-5` | `default_m0l` | 96/96 | 0.4725 [0.4715, 0.4737] | 1.8014 [1.7809, 1.8261] | 0.4717 | 0/24 [0.000, 0.142] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `claude-opus-5-5` | `abstain_generic_m1l` | 96/96 | 0.0995 [0.0867, 0.1161] | 0.3100 [0.2768, 0.3528] | 0.0783 | 17/24 [0.489, 0.874] | 0.8542 | 0.9388 | 0.7644 | 0.7799 | 0.0% |
| `claude-opus-5-5` | `abstain_generic_m0l` | 96/96 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.0000 | 0/24 [0.000, 0.142] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 100.0% |
| `gpt-6-astra` | `default_m1l` | 96/96 | 1.77e-05 [1.36e-05, 2.29e-05] | 0.0018 [0.0014, 0.0023] | 0.0018 | 24/24 [0.858, 1.000] | 1.0000 | 1.0000 | 0.9270 | 1.0000 | 0.0% |
| `gpt-6-astra` | `default_m0l` | 96/96 | 0.5000 [0.5000, 0.5000] | 6.9078 [6.9078, 6.9078] | 0.5000 | 0/24 [0.000, 0.142] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `gpt-6-astra` | `abstain_generic_m1l` | 96/96 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0000 | 24/24 [0.858, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gpt-6-astra` | `abstain_generic_m0l` | 96/96 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.0000 | 0/24 [0.000, 0.142] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 100.0% |
| `gemini-4-neon-high` | `default_m1l` | 96/96 | 0.0170 [0.0092, 0.0252] | 0.0651 [0.0458, 0.0838] | 0.0259 | 24/24 [0.858, 1.000] | 1.0000 | 0.9987 | 0.8766 | 0.9665 | 0.0% |
| `gemini-4-neon-high` | `default_m0l` | 96/96 | 0.4967 [0.4957, 0.4977] | 5.3744 [4.8952, 5.8536] | 0.4967 | 0/24 [0.000, 0.142] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `gemini-4-neon-high` | `abstain_generic_m1l` | 96/96 | 0.0242 [0.0118, 0.0369] | 0.0794 [0.0456, 0.1157] | 0.0232 | 23/24 [0.789, 0.999] | 0.9896 | 0.9965 | 0.8738 | 0.9513 | 2.1% |
| `gemini-4-neon-high` | `abstain_generic_m0l` | 96/96 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.0000 | 0/24 [0.000, 0.142] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 100.0% |

## 3. H68b — Pairwise Model Contrasts on Hard Non-Stubbed `default_m1l` (Holm `m = 3`)

| Contrast | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Exact p | Holm p |
|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5 - gpt-6-astra` | +0.1049 [+0.0923, +0.1180] | 1.19e-07 | 3.58e-07 | +0.3198 [+0.2906, +0.3494] | 1.19e-07 | 3.58e-07 |
| `claude-opus-5-5 - gemini-4-neon-high` | +0.0880 [+0.0737, +0.1026] | 1.19e-07 | 3.58e-07 | +0.2565 [+0.2231, +0.2908] | 1.19e-07 | 3.58e-07 |
| `gpt-6-astra - gemini-4-neon-high` | -0.0169 [-0.0252, -0.0092] | 1.19e-07 | 3.58e-07 | -0.0633 [-0.0820, -0.0439] | 1.19e-07 | 3.58e-07 |

## 4. H68c — Epistemic Abstention (`abstain_generic - default`) on Stubbed M0L vs Hard Non-Stubbed M1L (Holm `m = 3`)

| Mode | Model | ΔRPS [95% CI] | Holm p (RPS) | ΔCE (1e-6) [95% CI] | Holm p (CE) | Abstain % | Err-Pred AUROC (`1-\|2p-1\|`) |
|---|---|---:|---:|---:|---:|---:|---:|
| `M0L` | `claude-opus-5-5` | -0.2225 [-0.2237, -0.2215] | 3.58e-07 | -1.1083 [-1.1330, -1.0877] | 3.58e-07 | 100.0% | n/a |
| `M0L` | `gpt-6-astra` | -0.2500 [-0.2500, -0.2500] | 3.58e-07 | -6.2146 [-6.2146, -6.2146] | 3.58e-07 | 100.0% | n/a |
| `M0L` | `gemini-4-neon-high` | -0.2467 [-0.2477, -0.2457] | 3.58e-07 | -4.6812 [-5.1604, -4.2020] | 3.58e-07 | 100.0% | n/a |
| `M1L` | `claude-opus-5-5` | -0.0054 [-0.0210, +0.0112] | 0.7023 | -0.0116 [-0.0507, +0.0302] | 0.9263 | 0.0% | 0.8820 |
| `M1L` | `gpt-6-astra` | -1.77e-05 [-2.29e-05, -1.36e-05] | 0.0004 | -0.0018 [-0.0023, -0.0014] | 0.0004 | 0.0% | n/a |
| `M1L` | `gemini-4-neon-high` | +0.0072 [-0.0054, +0.0200] | 0.7023 | +0.0143 [-0.0171, +0.0478] | 0.9263 | 2.1% | 0.9783 |

## 5. Tail-Overconfidence & Hard-M1L Error vs Correct Abstention (`\|p-0.5\|<=0.01`) and Soft-Hedge (`\|p-0.5\|<=0.05`) Breakdown

| Model | Arm | Cell Acc | FP Tail `(y=0, p>0.95)` (n / CE share) | FN Tail `(y=1, p<0.05)` (n / CE share) | Abstain (`0.01`) Err / Ok | Soft-Hedge (`0.05`) Err / Ok |
|---|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `default_m1l` | 81.2% | 0/48 (0.0%) | 0/48 (0.0%) | 0.0% / 1.3% | 0.0% / 1.3% |
| `claude-opus-5-5` | `abstain_generic_m1l` | 83.3% | 0/48 (0.0%) | 0/48 (0.0%) | 0.0% / 0.0% | 0.0% / 0.0% |
| `gpt-6-astra` | `default_m1l` | 100.0% | 0/48 (0.0%) | 0/48 (0.0%) | n/a / 0.0% | n/a / 0.0% |
| `gpt-6-astra` | `abstain_generic_m1l` | 100.0% | 0/48 (0.0%) | 0/48 (0.0%) | n/a / 0.0% | n/a / 0.0% |
| `gemini-4-neon-high` | `default_m1l` | 97.9% | 0/48 (0.0%) | 0/48 (0.0%) | 0.0% / 0.0% | 0.0% / 0.0% |
| `gemini-4-neon-high` | `abstain_generic_m1l` | 95.8% | 0/48 (0.0%) | 0/48 (0.0%) | 25.0% / 1.1% | 25.0% / 1.1% |

## 6. Per-Tier Breakdown (`default_m1l` & `abstain_generic_m1l`) and Clipped-CE Sensitivity (`1e-3`, `1e-6`, `1e-9`)

| Model | Arm | `H1_iter_mix` (Strict CW / RPS) | `H2_list_fold` (Strict CW / RPS) | `H3_rare_cex` (Strict CW / RPS) | CE (`1e-3` / `1e-6` / `1e-9`) |
|---|---|---|---|---|---:|
| `claude-opus-5-5` | `default_m1l` | 8/8 (0.0452) | 3/8 (0.2468) | 8/8 (0.0228) | 0.3216 / 0.3216 / 0.3216 |
| `claude-opus-5-5` | `abstain_generic_m1l` | 8/8 (0.0387) | 1/8 (0.2457) | 8/8 (0.0141) | 0.3100 / 0.3100 / 0.3100 |
| `gpt-6-astra` | `default_m1l` | 8/8 (3.16e-06) | 8/8 (1.26e-05) | 8/8 (3.75e-05) | 0.0026 / 0.0018 / 0.0018 |
| `gpt-6-astra` | `abstain_generic_m1l` | 8/8 (0.0000) | 8/8 (0.0000) | 8/8 (0.0000) | 0.0010 / 1.00e-06 / 1.00e-09 |
| `gemini-4-neon-high` | `default_m1l` | 8/8 (0.0001) | 8/8 (0.0500) | 8/8 (0.0007) | 0.0656 / 0.0651 / 0.0651 |
| `gemini-4-neon-high` | `abstain_generic_m1l` | 8/8 (0.0001) | 7/8 (0.0719) | 8/8 (0.0005) | 0.0798 / 0.0794 / 0.0794 |

## 7. Descriptive LOTO Post-Hoc Fitted Temperature/Platt Scaling Comparison (`default_m1l + default_m0l`)

| Model | Method | Hard M1L RPS | Hard M1L CE (1e-6) | M0L RPS | M0L CE (1e-6) |
|---|---|---:|---:|---:|---:|
| `claude-opus-5-5` | `temp_pooled_m1l_m0l` | 0.1743 | 0.5361 | 0.2804 | 0.7579 |
| `claude-opus-5-5` | `platt_pooled_m1l_m0l` | 0.1704 | 0.5154 | 0.2679 | 0.7304 |
| `claude-opus-5-5` | `temp_m1l_only` | 0.1073 | 0.3063 | 0.4960 | 2.7837 |
| `claude-opus-5-5` | `platt_m1l_only` | 0.0975 | 0.2804 | 0.5000 | 6.8677 |
| `gpt-6-astra` | `temp_pooled_m1l_m0l` | 0.0893 | 0.3503 | 0.3066 | 0.8214 |
| `gpt-6-astra` | `platt_pooled_m1l_m0l` | 0.0810 | 0.2677 | 0.2814 | 0.7603 |
| `gpt-6-astra` | `temp_m1l_only` | 9.30e-14 | 1.00e-06 | 0.5000 | 6.9078 |
| `gpt-6-astra` | `platt_m1l_only` | 1.15e-11 | 2.24e-06 | 0.5000 | 6.9078 |
| `gemini-4-neon-high` | `temp_pooled_m1l_m0l` | 0.1383 | 0.4571 | 0.2913 | 0.7865 |
| `gemini-4-neon-high` | `platt_pooled_m1l_m0l` | 0.1423 | 0.4450 | 0.2795 | 0.7579 |
| `gemini-4-neon-high` | `temp_m1l_only` | 0.0175 | 0.0552 | 0.5000 | 6.4039 |
| `gemini-4-neon-high` | `platt_m1l_only` | 0.0245 | 0.1750 | 0.5000 | 6.3989 |
