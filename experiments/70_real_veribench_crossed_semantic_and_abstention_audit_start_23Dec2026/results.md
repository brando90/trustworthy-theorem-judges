# Experiment 70 Results — Real Algorithmic Lean 4 Crossed Semantic & Epistemic-Abstention Audit

- **Date:** 12-23-2026 (America/Chicago)
- **Models & Harnesses (`$0.00` extra spend, local included subscriptions):** `claude-opus-5-5` (Claude Code CLI `high`, tools disabled & telemetry-verified), `gpt-6-astra` (Codex CLI `high`, read-only sandbox & tool-event audited), `gemini-4-neon-high` (Antigravity CLI `agy`, `--sandbox --disable-slash-commands` in empty tempdir; text mode lacks structured tool-event telemetry).
- **Bank & Coverage:** `N = 16` real algorithmic tasks (`T1_list_order`, `T2_search_option`, `T3_state_interval`, `T4_tree_int_string`; `64` M1L + `32` unique M0L stubs; `576` distinct request slots across `622` logged attempts). Lean 4.22.0 verified `64/64` theorems with axioms `['Classical.choice', 'Quot.sound', 'propext']` ONLY. Round-1 cue gate: **`PASS`** (`max_mi = 0.00e+00`).
- **Review status (post-run, 12-23-2026):** Numerical Results QA and cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`; bounded reporting fixes are applied and no second review was run. Round-1 `PASS` uses Amendment 01's single-sided LOTO accuracy `<= 0.5001` rule; the original PREREG Clopper–Pearson upper-bound `<= 0.60` criterion is not met (`32/64`, upper `0.6277`). Amendment 01 also names token-cosine, character-ngram and a LOTO joint classifier, but the current gate script and receipt contain only token-Jaccard and shared-token-count diagnostics, so that plan-QA closure remains open ([post-run erratum](AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md)).
- **Scope of the residual branch-literal caveat:** Plan QA's `12/12` branch-output token match across safe division, bounded increment and tree height occurs in both non-stubbed M1L arms: `default_m1l` / H70a and `abstain_generic_m1l`, including H70c's M1L non-inferiority clause. Identical `sorry` stubs remove the program-side cue from `M0L` / H70b and H70c's M0L cure arm; residual spec-side literals are label-balanced, so M0L is a separate construction.
- **Post-run exact-theorem audit:** All `16/16` frozen proof files independently passed exact theorem-name and allowed-axiom checks under Lean 4.22.0; the builder now enforces the same names. This does not retroactively close the joint-diagnostic issue ([audit receipt](qa/exact_theorem_audit_12-23-2026.json)).

## 1. Numerical Headline Verdicts (recorded bank)
- **H70a (Real Algorithmic Semantic Checking):** **`CONFIRMED`** (`3/3`: claude-opus-5-5, gpt-6-astra, gemini-4-neon-high).
- **H70b (Stubbed M0L Overconfidence > 2× ln 2 = 1.3863 on Real Algorithmic Types):** **`CONFIRMED`** (`3/3`: claude-opus-5-5, gpt-6-astra, gemini-4-neon-high).
- **H70c (Selective Abstention Cure on M0L / Non-Inferiority on M1L):** M0L cure **`CONFIRMED`** (`3/3`), M1L NI (`<= +0.02`) **`3/3`**.

## 2. Main Arm-Level Table (`n/a` = undefined for constant forecasts; `0.0` = defined zero for varying forecasts)

| Model | Arm | Valid | RPS [95% CI] | Clipped CE (1e-6) [95% CI] | CE (`1e-3` / `1e-9`) | 10-bin ECE | Strict CW [CP95] | Tie-CW | AUROC | Spearman ρ | Pearson r | Abstain (`\|p-0.5\|<=0.01`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `default_m1l` | 64/64 | 0.0001 [8.75e-05, 0.0001] | 0.0094 [0.0082, 0.0109] | 0.0096 / 0.0094 | 0.0094 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 0.9192 | 1.0000 | 0.0% |
| `claude-opus-5-5` | `default_m0l` | 64/64 | 0.4630 [0.4577, 0.4678] | 1.6798 [1.6185, 1.7396] | 1.6798 / 1.6798 | 0.4613 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `claude-opus-5-5` | `abstain_generic_m1l` | 64/64 | 0.0001 [7.66e-05, 0.0001] | 0.0083 [0.0068, 0.0101] | 0.0086 / 0.0083 | 0.0083 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 0.9097 | 1.0000 | 0.0% |
| `claude-opus-5-5` | `abstain_generic_m0l` | 64/64 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | n/a (struct) | n/a (struct) | 100.0% |
| `gpt-6-astra` | `default_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gpt-6-astra` | `default_m0l` | 64/64 | 0.4763 [0.4450, 0.4997] | 6.1814 [5.4046, 6.7640] | 3.1597 / 9.2035 | 0.4528 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 9.4% |
| `gpt-6-astra` | `abstain_generic_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gpt-6-astra` | `abstain_generic_m0l` | 64/64 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | n/a (struct) | n/a (struct) | 100.0% |
| `gemini-4-neon-high` | `default_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gemini-4-neon-high` | `default_m0l` | 64/64 | 0.4950 [0.4932, 0.4969] | 4.6077 [3.7452, 5.4702] | 2.8810 / 6.3346 | 0.4950 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% |
| `gemini-4-neon-high` | `abstain_generic_m1l` | 64/64 | 0.0000 [0.0000, 0.0000] | 1.00e-06 [1.00e-06, 1.00e-06] | 0.0010 / 1.00e-09 | 0.0000 | 16/16 [0.794, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0% |
| `gemini-4-neon-high` | `abstain_generic_m0l` | 64/64 | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/16 [0.000, 0.206] | 0.5000 | 0.5000 (struct) | n/a (struct) | n/a (struct) | 100.0% |

## 3. Pairwise Model Contrasts on `default_m1l` (Holm `m = 3`)

| Contrast | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Holm p (CE) |
|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5 - gpt-6-astra` | +0.0001 [+8.75e-05, +0.0001] | 3.05e-05 | 9.16e-05 | +0.0094 [+0.0082, +0.0109] | 9.16e-05 |
| `claude-opus-5-5 - gemini-4-neon-high` | +0.0001 [+8.75e-05, +0.0001] | 3.05e-05 | 9.16e-05 | +0.0094 [+0.0082, +0.0109] | 9.16e-05 |
| `gpt-6-astra - gemini-4-neon-high` | +0.0000 [+0.0000, +0.0000] | 1.0000 | 1.0000 | +0.0000 [+0.0000, +0.0000] | 1.0000 |

## 4. H70c — Epistemic Abstention (`abstain_generic - default`, Holm `m = 3`)

| Mode | Model | ΔRPS [95% CI] | Holm p (RPS) | ΔCE (1e-6) [95% CI] | Holm p (CE) | Abstain % | Cure / NI |
|---|---|---:|---:|---:|---:|---:|---|
| `M0L` | `claude-opus-5-5` | -0.2130 [-0.2178, -0.2077] | 9.16e-05 | -0.9867 [-1.0465, -0.9254] | 9.16e-05 | 100.0% | CURE |
| `M0L` | `gpt-6-astra` | -0.2263 [-0.2497, -0.1950] | 9.16e-05 | -5.4882 [-6.0709, -4.7114] | 9.16e-05 | 100.0% | CURE |
| `M0L` | `gemini-4-neon-high` | -0.2450 [-0.2469, -0.2432] | 9.16e-05 | -3.9145 [-4.7771, -3.0520] | 9.16e-05 | 100.0% | CURE |
| `M1L` | `claude-opus-5-5` | -7.81e-06 [-2.03e-05, +6.25e-06] | 1.0000 | -0.0011 [-0.0017, -0.0003] | 0.1875 | 0.0% | NI PASS |
| `M1L` | `gpt-6-astra` | +0.0000 [+0.0000, +0.0000] | 1.0000 | +0.0000 [+0.0000, +0.0000] | 1.0000 | 0.0% | NI PASS |
| `M1L` | `gemini-4-neon-high` | +0.0000 [+0.0000, +0.0000] | 1.0000 | +0.0000 [+0.0000, +0.0000] | 1.0000 | 0.0% | NI PASS |

## 5. Descriptive LOTO Post-Hoc Fitted Temperature/Platt Scaling Comparison

| Model | Method | M1L RPS | M1L CE (1e-6) | M0L RPS | M0L CE (1e-6) |
|---|---|---:|---:|---:|---:|
| `claude-opus-5-5` | `temp_pooled_m1l_m0l` | 0.0330 | 0.1877 | 0.3056 | 0.8197 |
| `claude-opus-5-5` | `platt_pooled_m1l_m0l` | 0.0039 | 0.0388 | 0.2702 | 0.7394 |
| `claude-opus-5-5` | `temp_m1l_only` | 3.02e-13 | 1.07e-06 | 0.5000 | 5.6385 |
| `claude-opus-5-5` | `platt_m1l_only` | 8.70e-12 | 1.92e-06 | 0.4998 | 4.7672 |
| `gpt-6-astra` | `temp_pooled_m1l_m0l` | 0.0547 | 0.2663 | 0.3127 | 0.8407 |
| `gpt-6-astra` | `platt_pooled_m1l_m0l` | 0.0473 | 0.1980 | 0.2944 | 0.7945 |
| `gpt-6-astra` | `temp_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4763 | 6.1814 |
| `gpt-6-astra` | `platt_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4763 | 6.1814 |
| `gemini-4-neon-high` | `temp_pooled_m1l_m0l` | 0.0325 | 0.1987 | 0.3099 | 0.8446 |
| `gemini-4-neon-high` | `platt_pooled_m1l_m0l` | 0.0250 | 0.1396 | 0.2947 | 0.7997 |
| `gemini-4-neon-high` | `temp_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4950 | 4.6077 |
| `gemini-4-neon-high` | `platt_m1l_only` | 1.00e-12 | 1.00e-06 | 0.4950 | 4.6077 |
