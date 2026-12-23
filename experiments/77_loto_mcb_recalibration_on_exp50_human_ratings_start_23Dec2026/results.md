# Experiment 77 Results — Leak-Free LOTO Murphy MCB Recalibration on Experiment 50 Real Human Expert Ratings (Diagnostic)

- **Date:** 12-23-2026 (America/Chicago) | **Spend:** `$0.00` (`0` new LLM calls; 100% deterministic CPU Python over 449 expert ratings, 175 artifacts, 50 tasks).
- **Scope:** Diagnostic study on opened `DEV_HISTORY_449` (not a sealed Wave-2 confirmation). Set-aware constant RPS `= 0.1186`; LORO human baseline RPS `= 0.0816` (shrunk `λ = 0.1` toward `set_aware_const`, Exp 50 primary) / `0.0876` (unshrunk).
- **Uncertainty note:** All 50-task unstratified artifact-weighted cluster bootstrap 95% CIs (`B = 10,000`; Percentile, BCa, and Bayesian Dirichlet stored in `results/summary77.json`) condition on the fixed out-of-fold LOTO forecasts and do not include nested refitting uncertainty. All 450/450 Nelder-Mead LOTO fold optimizations converged (`res.success == True`).
- **Headline takeaway:** One-parameter LOTO temperature scaling (`loto_temp`) cuts `A_astra`'s Murphy `MCB` by 43% (`0.0319 -> 0.0182`) and flips `A_astra` from failing to beating the set-aware constant (`-0.0168 [-0.0468, +0.0138]` -> `-0.0300 [-0.0571, -0.0047]`). However, across `A_argon`, `A_opus`, `A_ensemble`, and `A_loto_simplex_ord_ens`, out-of-fold `MCB` remains `0.0116–0.0148` and **0/13 arms clear the pre-registered `+0.01` held-out human non-inferiority margin** against Experiment 50's primary shrunk (`λ = 0.1`, `0.0816`) human baseline (4/13 clear against the unshrunk `0.0876` baseline).

| Arm | Method | Rating RPS (Old / New) | Emp-H RPS | DSC (↑) | MCB (↓) | MCB Share | CE / TVD | ΔRPS vs Const [95% Pct] | ΔRPS vs Human (λ=0.1) [95% Pct] | ΔRPS vs Human (Unshrunk) [95% Pct] | NI `<= +0.01`? |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `A_argon` | `raw` | 0.0765 (0.1328/0.0342) | 0.0465 | 0.0970 | 0.0135 | 29.1% | 1.003 / 0.340 | -0.0421 [-0.0708, -0.0140] | -0.0051 [-0.0226, +0.0143] | -0.0111 [-0.0298, +0.0085] | FAIL |
| `A_argon` | `loto_temp` | 0.0763 (0.1295/0.0364) | 0.0463 | 0.0965 | 0.0129 | 27.8% | 0.997 / 0.356 | -0.0423 [-0.0701, -0.0150] | -0.0053 [-0.0223, +0.0134] | -0.0112 [-0.0296, +0.0077] | FAIL |
| `A_argon` | `loto_ord_shift` | 0.0767 (0.1292/0.0373) | 0.0467 | 0.0960 | 0.0127 | 27.2% | 1.000 / 0.360 | -0.0419 [-0.0696, -0.0152] | -0.0049 [-0.0221, +0.0139] | -0.0109 [-0.0293, +0.0083] | FAIL |
| `A_opus` | `raw` | 0.0786 (0.1307/0.0394) | 0.0486 | 0.0937 | 0.0123 | 25.3% | 1.007 / 0.386 | -0.0400 [-0.0681, -0.0124] | -0.0030 [-0.0195, +0.0143] | -0.0090 [-0.0268, +0.0090] | FAIL |
| `A_opus` | `loto_temp` | 0.0791 (0.1354/0.0368) | 0.0491 | 0.0925 | 0.0116 | 23.7% | 1.013 / 0.376 | -0.0395 [-0.0687, -0.0106] | -0.0025 [-0.0197, +0.0159] | -0.0085 [-0.0270, +0.0104] | FAIL |
| `A_opus` | `loto_ord_shift` | 0.0799 (0.1360/0.0378) | 0.0499 | 0.0923 | 0.0122 | 24.5% | 1.020 / 0.379 | -0.0387 [-0.0678, -0.0099] | -0.0017 [-0.0191, +0.0169] | -0.0077 [-0.0263, +0.0114] | FAIL |
| `A_astra` | `raw` | 0.1019 (0.1847/0.0397) | 0.0719 | 0.0900 | 0.0319 | 44.4% | 1.371 / 0.373 | -0.0168 [-0.0468, +0.0138] | +0.0203 [-0.0036, +0.0493] | +0.0143 [-0.0108, +0.0435] | FAIL |
| `A_astra` | `loto_temp` | 0.0886 (0.1469/0.0449) | 0.0586 | 0.0895 | 0.0182 | 31.0% | 1.108 / 0.411 | -0.0300 [-0.0571, -0.0047] | +0.0070 [-0.0118, +0.0290] | +0.0011 [-0.0191, +0.0234] | FAIL |
| `A_astra` | `loto_ord_shift` | 0.0901 (0.1562/0.0405) | 0.0601 | 0.0881 | 0.0182 | 30.3% | 1.164 / 0.407 | -0.0285 [-0.0560, -0.0019] | +0.0085 [-0.0107, +0.0311] | +0.0025 [-0.0179, +0.0253] | FAIL |
| `A_ensemble` | `raw` | 0.0780 (0.1389/0.0323) | 0.0480 | 0.0968 | 0.0148 | 30.8% | 1.006 / 0.350 | -0.0406 [-0.0688, -0.0129] | -0.0036 [-0.0215, +0.0163] | -0.0096 [-0.0287, +0.0106] | FAIL |
| `A_ensemble` | `loto_temp` | 0.0780 (0.1353/0.0351) | 0.0480 | 0.0962 | 0.0142 | 29.6% | 1.006 / 0.367 | -0.0406 [-0.0680, -0.0136] | -0.0036 [-0.0209, +0.0155] | -0.0095 [-0.0281, +0.0101] | FAIL |
| `A_ensemble` | `loto_ord_shift` | 0.0791 (0.1384/0.0347) | 0.0491 | 0.0957 | 0.0148 | 30.2% | 1.016 / 0.369 | -0.0395 [-0.0670, -0.0124] | -0.0025 [-0.0202, +0.0172] | -0.0084 [-0.0274, +0.0115] | FAIL |
| `A_loto_simplex_ord_ens` | `loto_simplex_ord` | 0.0781 (0.1331/0.0369) | 0.0481 | 0.0939 | 0.0121 | 25.1% | 1.005 / 0.364 | -0.0405 [-0.0684, -0.0134] | -0.0035 [-0.0211, +0.0157] | -0.0094 [-0.0282, +0.0102] | FAIL |

### Three-Bootstrap Sensitivity (Paired ΔRPS vs Held-Out Human, `λ = 0.1`)

| Arm | Method | Mean ΔRPS | Percentile 95% CI | BCa 95% CI | Bayesian Dirichlet 95% CI |
|---|---|---:|---:|---:|---:|
| `A_argon` | `raw` | -0.0051 | [-0.0226, +0.0143] | [-0.0214, +0.0160] | [-0.0217, +0.0151] |
| `A_argon` | `loto_temp` | -0.0053 | [-0.0223, +0.0134] | [-0.0215, +0.0147] | [-0.0215, +0.0141] |
| `A_argon` | `loto_ord_shift` | -0.0049 | [-0.0221, +0.0139] | [-0.0210, +0.0153] | [-0.0213, +0.0145] |
| `A_opus` | `raw` | -0.0030 | [-0.0195, +0.0143] | [-0.0191, +0.0148] | [-0.0187, +0.0142] |
| `A_opus` | `loto_temp` | -0.0025 | [-0.0197, +0.0159] | [-0.0191, +0.0165] | [-0.0188, +0.0161] |
| `A_opus` | `loto_ord_shift` | -0.0017 | [-0.0191, +0.0169] | [-0.0185, +0.0175] | [-0.0182, +0.0171] |
| `A_astra` | `raw` | +0.0203 | [-0.0036, +0.0493] | [-0.0007, +0.0556] | [-0.0018, +0.0513] |
| `A_astra` | `loto_temp` | +0.0070 | [-0.0118, +0.0290] | [-0.0097, +0.0319] | [-0.0108, +0.0300] |
| `A_astra` | `loto_ord_shift` | +0.0085 | [-0.0107, +0.0311] | [-0.0084, +0.0345] | [-0.0094, +0.0323] |
| `A_ensemble` | `raw` | -0.0036 | [-0.0215, +0.0163] | [-0.0200, +0.0179] | [-0.0204, +0.0170] |
| `A_ensemble` | `loto_temp` | -0.0036 | [-0.0209, +0.0155] | [-0.0198, +0.0166] | [-0.0200, +0.0161] |
| `A_ensemble` | `loto_ord_shift` | -0.0025 | [-0.0202, +0.0172] | [-0.0188, +0.0186] | [-0.0191, +0.0179] |
| `A_loto_simplex_ord_ens` | `loto_simplex_ord` | -0.0035 | [-0.0211, +0.0157] | [-0.0199, +0.0171] | [-0.0201, +0.0163] |
