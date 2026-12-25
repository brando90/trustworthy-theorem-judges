# Experiment 78 Results — Matched Method 2 (Pearson, Raw & Recalibrated) vs Method 4 (RPS, CE, Brier) on 449 Real Human Ratings (Diagnostic)

- **Date:** 12-25-2026 (America/Chicago) | **Spend:** `$0.00` (`0` new LLM calls; 100% deterministic CPU Python over 449 expert ratings, 175 artifacts, 50 tasks).
- **Scope:** Strictly diagnostic on opened `DEV_HISTORY_449` (not sealed Wave-2 confirmation). Exact Exp 50 anchors verified `< 1e-12`: set-aware constant RPS `= 0.1186`; LORO human baseline `= 0.0816` (shrunk `λ=0.1`) / `0.0876` (unshrunk).
- **Uncertainty & protocol notes:** Nested LOTO task-cluster bootstrap 95% CIs (`B = 10,000`) condition on fixed out-of-fold predictions; 500-split ranges are central 95% inter-split intervals (2.5th–97.5th percentiles across 500 identical stratified `25/10/15` task-disjoint splits). In nested LOTO, inner 5-fold partitions were drawn per method and averaged across fold means (while all 500 stratified splits share identical partitions across methods). In Family B `M2`, isotropic `L2` shrinkage on scale-invariant `neg_pearson` does not regularize the direction of `β` (yielding the unregularized OLS direction).
- **Headline takeaway (`H78a` & `H78b` verdicts):** (1) **Family A (simplex mixture of already-distributional H4 forecasts):** `H78a` is not supported—`M4_rps` ties `M2_pearson_raw` (LOTO `ΔRPS = +0.0013 [-0.0006, +0.0032]`, 500-split `42.0%` win) and `M2_pearson_recal` (LOTO `+0.0002 [-0.0009, +0.0015]`, 500-split `63.8%` win), showing that when base forecasts are already probability distributions on the target scale, simplex weighting is nearly insensitive to the objective. (2) **Family B (6-feature ordinal judge on judge means + spreads):** `H78a` is confirmed (`M4_rps` beats uncalibrated `M2_pearson_raw` on **`100.0%` [500/500] of splits**, LOTO `ΔRPS = -0.0910 [-0.1165, -0.0642]`, 500-split `-0.0882 [-0.1225, -0.0538]`, cutting `MCB` from `0.1019` to `0.0133`); leak-free in-fold post-hoc ordinal fitting (`M2_pearson_recal`) eliminates the `MCB` gap (`0.0131` vs `0.0133`), while `M4_rps` retains a **`76.6%` (383/500) split win rate** driven by higher discrimination (`DSC` `0.0944` vs `0.0920` LOTO; 500-split `Mean ΔDSC = +0.0035`), with both LOTO (`-0.0023 [-0.0061, +0.0005]`) and 500-split (`-0.0042 [-0.0176, +0.0097]`) 95% intervals crossing `0` (`H78b` directional, not statistically established at `N = 50`).

## Family A — 3-Company Simplex Mixture + 2-Param Ordinal Head (50-Fold Nested LOTO)

| Method | Rating RPS (Old / New) | DSC (↑) | MCB (↓) | CE (↓) | TVD (↓) | Spearman | Pearson | ΔRPS vs Const [95% Pct] |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `M2_pearson_raw` | 0.0778 (0.1356/0.0345) | 0.0957 | 0.0135 | 1.000 | 0.356 | 0.8327 | 0.8531 | -0.0408 [-0.0690, -0.0129] |
| `M2_pearson_recal` | 0.0789 (0.1355/0.0365) | 0.0943 | 0.0133 | 1.010 | 0.367 | 0.8254 | 0.8466 | -0.0397 [-0.0674, -0.0126] |
| `M4_rps` | 0.0792 (0.1356/0.0368) | 0.0941 | 0.0133 | 1.015 | 0.369 | 0.8183 | 0.8458 | -0.0395 [-0.0674, -0.0122] |
| `M4_ce` | 0.0776 (0.1329/0.0362) | 0.0956 | 0.0132 | 1.003 | 0.366 | 0.8337 | 0.8550 | -0.0410 [-0.0688, -0.0137] |
| `M4_brier` | 0.0785 (0.1370/0.0346) | 0.0959 | 0.0144 | 1.014 | 0.365 | 0.8281 | 0.8517 | -0.0401 [-0.0687, -0.0119] |

### Paired Contrasts (Nested LOTO & 500 Stratified Task Splits)

| Contrast | LOTO ΔRPS [95% Pct] | 500-Split Mean ΔRPS [95%] | 500-Split RPS Win% | 500-Split Mean ΔCE | 500-Split Mean ΔMCB | 500-Split Mean ΔDSC |
|---|---:|---:|---:|---:|---:|---:|
| `M4_rps - M2_pearson_raw` | +0.0013 [-0.0006, +0.0032] | +0.0009 [-0.0029, +0.0074] | 42.0% | +0.0072 | +0.0009 | -0.0000 |
| `M4_rps - M2_pearson_recal` | +0.0002 [-0.0009, +0.0015] | -0.0003 [-0.0029, +0.0018] | 63.8% | -0.0009 | -0.0003 | -0.0000 |
| `M4_rps - M4_ce` | +0.0015 [+0.0003, +0.0030] | +0.0005 [-0.0018, +0.0030] | 28.8% | +0.0028 | +0.0004 | -0.0001 |
| `M4_rps - M4_brier` | +0.0007 [-0.0021, +0.0037] | -0.0001 [-0.0044, +0.0068] | 59.0% | -0.0076 | -0.0001 | -0.0000 |

## Family B — 6-Feature (3 Means + 3 Stds) Ordinal Cumulative-Logit Model (50-Fold Nested LOTO)

| Method | Rating RPS (Old / New) | DSC (↑) | MCB (↓) | CE (↓) | TVD (↓) | Spearman | Pearson | ΔRPS vs Const [95% Pct] |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `M2_pearson_raw` | 0.1698 (0.1529/0.1825) | 0.0920 | 0.1019 | 1.838 | 0.645 | 0.8119 | 0.8549 | +0.0512 [+0.0165, +0.0831] |
| `M2_pearson_recal` | 0.0811 (0.1327/0.0424) | 0.0920 | 0.0131 | 1.096 | 0.380 | 0.8034 | 0.8438 | -0.0375 [-0.0631, -0.0140] |
| `M4_rps` | 0.0789 (0.1263/0.0433) | 0.0944 | 0.0133 | 1.082 | 0.382 | 0.8147 | 0.8577 | -0.0397 [-0.0653, -0.0162] |
| `M4_ce` | 0.0801 (0.1345/0.0393) | 0.0934 | 0.0135 | 1.046 | 0.381 | 0.8042 | 0.8463 | -0.0386 [-0.0657, -0.0133] |
| `M4_brier` | 0.0841 (0.1465/0.0372) | 0.0911 | 0.0151 | 1.080 | 0.371 | 0.8038 | 0.8249 | -0.0346 [-0.0615, -0.0093] |

### Paired Contrasts (Nested LOTO & 500 Stratified Task Splits)

| Contrast | LOTO ΔRPS [95% Pct] | 500-Split Mean ΔRPS [95%] | 500-Split RPS Win% | 500-Split Mean ΔCE | 500-Split Mean ΔMCB | 500-Split Mean ΔDSC |
|---|---:|---:|---:|---:|---:|---:|
| `M4_rps - M2_pearson_raw` | -0.0910 [-0.1165, -0.0642] | -0.0882 [-0.1225, -0.0538] | 100.0% | -0.7332 | -0.0826 | +0.0055 |
| `M4_rps - M2_pearson_recal` | -0.0023 [-0.0061, +0.0005] | -0.0042 [-0.0176, +0.0097] | 76.6% | -0.0433 | -0.0007 | +0.0035 |
| `M4_rps - M4_ce` | -0.0012 [-0.0061, +0.0034] | -0.0025 [-0.0120, +0.0101] | 78.2% | +0.0399 | -0.0008 | +0.0017 |
| `M4_rps - M4_brier` | -0.0052 [-0.0129, +0.0012] | -0.0026 [-0.0177, +0.0126] | 67.0% | +0.0119 | -0.0010 | +0.0015 |

