# Experiment 79 Results — `N = 24` Real VB256 Cue-Matched, Wrong-Program-Certified Completeness & Soundness Benchmark

- **Date:** 12-25-2026 | **Spend:** `$0.00` (local included subscriptions; `432/432` valid calls across 3 frontier companies; note Gemini `agy --print` text mode records static `tool_used=False`/`pin_ok=True` without structured tool telemetry).
- **Bank & Outer-LOTO Cue Gate:** `24` kernel-clean VB256 tasks across `6` domains (`17` MIT 6.858 `security`, `3` `easy`, `1` `finance`, `1` `gov_cert`, `1` `rfc`, `1` `crypto`; `16/24` brand-new vs Exp 71), `100%` Lean-4.22 uniqueness-complete `Post_gold` for `fn_def` under `Pre` (`168/168` theorems, standard axioms only), `100%` wrong-program-certified non-redundant, `max_abs_op_deltas = 0` for `6` counts (`{neg, imp, iff, ge, gt, rev_fn_eq}`) and `<= 1` for `4` counts (`{conj, disj, le, lt}`). Constant RPS `= 0.2222`; Gold-free Outer-LOTO (12-feature operator-count/length representation) `= 0.2244/0.2156` (post-hoc audit noted residual algebraic-identity rewrite tokens `0 +` / `const = var` giving 4-regex LOTO LogReg `RPS = 0.1460`, which `M2` beats by `> 0.118` RPS); With-gold Outer-LOTO `sim_only_rf = 0.1094` (AUROC `0.8906`) and `full_lexical_rf = 0.1219` (AUROC `0.8984`).
- **Verdicts:** **`H79a` CONFIRMED (`3/3` models)** vs Constant, vs paired `full_lexical_rf` (`0.1219`), and vs stronger paired `sim_only_rf` (`0.1094`, Holm `m = 3` `p <= 0.0074`); **`H79b` CONFIRMED (`3/3` models)** (`M2 - M1_equiv`, joint `m = 9` Holm `p <= 0.0015` across all `9/9` confirmatory contrasts); **`H79c` NOT CONFIRMED** (`0/3` on detection rate at `24/24` ceiling, Holm `p = 1.0000`; `1/3` on RPS, Opus only).

| Model | Mode | RPS [95% CI] | CE (ε=1e-6) | AUROC | RW FA | Uns Det | Inc Det |
|---|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `M1_equiv` | 0.1234 [0.0773, 0.1736] | 0.4260 | 0.9210 | 11/24 | 24/24 | 24/24 |
| `claude-opus-5-5` | `M2` | 0.0062 [0.0018, 0.0144] | 0.0527 | 1.0000 | 0/24 | 24/24 | 24/24 |
| `gpt-6-astra` | `M1_equiv` | 0.2960 [0.2549, 0.3248] | 2.0570 | 0.8542 | 22/24 | 24/24 | 24/24 |
| `gpt-6-astra` | `M2` | 0.0275 [0.0000, 0.0686] | 0.2571 | 0.9753 | 2/24 | 24/24 | 24/24 |
| `gemini-4-neon-high` | `M1_equiv` | 0.0809 [0.0278, 0.1356] | 0.5964 | 0.9488 | 6/24 | 24/24 | 24/24 |
| `gemini-4-neon-high` | `M2` | 0.0001 [0.0000, 0.0002] | 0.0025 | 1.0000 | 0/24 | 24/24 | 24/24 |

## Pre-Registered Paired Contrasts (`N = 24` Tasks, 10,000-Draw Task Bootstrap, Holm `m = 3` / Joint `m = 6` `{H79a-Const, H79b}` / Joint `m = 9` All Confirmatory)

| Model | H79a `M2 - Const` (m=3 / m=9) | H79a `M2 - HardCueRF` (paired, m=3 / m=9) | H79a `M2 - SimOnlyRF` (paired, m=3) | H79b `M2 - M1_equiv` (m=3 / m=9) | H79c `Inc - Uns` RPS [95% CI] (m=3) / Det (m=3) |
|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | -0.2160 [-0.2204, -0.2078] (<0.0001 / <0.0001) | -0.1157 [-0.1510, -0.0840] (<0.0001 / <0.0001) | -0.1032 [-0.1497, -0.0639] (<0.0001) | -0.1172 [-0.1637, -0.0719] (<0.0001 / <0.0001) | +0.0057 [+0.0012, +0.0136] (<0.0001) / +0.000 (1.0000) |
| `gpt-6-astra` | -0.1947 [-0.2222, -0.1533] (<0.0001 / <0.0001) | -0.0944 [-0.1423, -0.0427] (0.0015 / 0.0015) | -0.0819 [-0.1373, -0.0278] (0.0072) | -0.2685 [-0.3104, -0.2151] (<0.0001 / <0.0001) | +0.0000 [+0.0000, +0.0000] (0.1263) / +0.000 (1.0000) |
| `gemini-4-neon-high` | -0.2221 [-0.2222, -0.2220] (<0.0001 / <0.0001) | -0.1218 [-0.1577, -0.0880] (<0.0001 / <0.0001) | -0.1093 [-0.1559, -0.0676] (<0.0001) | -0.0808 [-0.1359, -0.0281] (<0.0001 / <0.0001) | +0.0001 [+0.0000, +0.0003] (0.1263) / +0.000 (1.0000) |

## Sensitivity Disclosure (`N = 20` Excluding `4` Custom `source.py`-Divergent Tasks)

- Dual-company QA identified `4/24` tasks where `build_bank79.py` custom Lean templates diverge from `source.py` (`easy_set__32_divisible_by_seven_and_eight_count`, where substituting `f -> countDivBy7And8` renders a displayed tautology; `158_unsafetlscompression_safe`; `38_unsafetofukey_safe`; and `my_exposure_utilization_ok`). `exp79_gold_unique` proves uniqueness for `fn_def` under `Pre`, not `source.py` on those `4` tasks. Tasks `158` and `easy_set__32` account for both `2/24` of `gpt-6-astra`'s `M2` rewrite false alarms.
- Excluding those `4` tasks (`N = 20`), `M2` `RW FA = 0/20` on all `3/3` models and `H79b` (`M2 - M1_equiv`) remains confirmed on `3/3` models: `claude-opus-5-5` `-0.0872` (`p <0.0001`), `gpt-6-astra` `-0.2885` (`p <0.0001`), and `gemini-4-neon-high` `-0.0314` (`p <0.0001`).
