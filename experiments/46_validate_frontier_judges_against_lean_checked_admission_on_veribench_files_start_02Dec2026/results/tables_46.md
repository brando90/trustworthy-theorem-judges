### H1: Y_admit, pooled Set A + Set B

n = 489 items, 110 task clusters. Set-aware fold-wise constant: RPS 0.1723, CE 0.5295, TVD 0.3436.

| Arm (type) | parsed | RPS | dRPS [95% CI] | CE | dCE [95% CI] | TVD | dTVD [95% CI] | verdict | AUROC | Spearman | Pearson |
|---|---:|---:|---|---:|---|---:|---|---|---:|---:|---:|
| `gpt-6-astra` (frontier) | 100.0% | 0.0414 | -0.1309 [-0.1468, -0.1125] | 0.1649 | -0.3645 [-0.4191, -0.2977] | 0.0611 | -0.2824 [-0.3006, -0.2598] | TRUE | 0.959 | 0.700 | 0.873 |
| `gpt-6.1-sol` (frontier) | 100.0% | 0.0503 | -0.1220 [-0.1400, -0.1009] | 0.2081 | -0.3213 [-0.3887, -0.2412] | 0.0693 | -0.2743 [-0.2942, -0.2497] | TRUE | 0.963 | 0.686 | 0.847 |
| `claude-opus-5-5` (frontier) | 100.0% | 0.0412 | -0.1311 [-0.1450, -0.1144] | 0.1775 | -0.3520 [-0.3876, -0.3088] | 0.1380 | -0.2055 [-0.2260, -0.1789] | TRUE | 0.972 | 0.679 | 0.893 |
| `gemini-4-argon` (frontier) | 100.0% | 0.0484 | -0.1240 [-0.1386, -0.1052] | 0.1830 | -0.3465 [-0.3970, -0.2807] | 0.0727 | -0.2709 [-0.2901, -0.2454] | TRUE | 0.946 | 0.702 | 0.851 |
| `frontier_ensemble` (frontier ensemble) | - | 0.0347 | -0.1376 [-0.1510, -0.1213] | 0.1319 | -0.3975 [-0.4325, -0.3546] | 0.0852 | -0.2584 [-0.2759, -0.2355] | TRUE | 0.980 | 0.691 | 0.894 |
| `Kimi K3` (open-weight extra) | 6.1% | 0.2348 | +0.0625 [+0.0373, +0.0866] | 0.6527 | +0.1232 [+0.0588, +0.1837] | 0.4713 | +0.1277 [+0.0882, +0.1636] | INCOMPLETE | 0.567 | 0.231 | 0.238 |
| `GLM 5.3` (open-weight extra) | 3.7% | 0.2410 | +0.0687 [+0.0478, +0.0892] | 0.6698 | +0.1403 [+0.0882, +0.1903] | 0.4836 | +0.1401 [+0.1104, +0.1677] | INCOMPLETE | 0.543 | 0.188 | 0.198 |
| `DeepSeek V4.1 Flash 1017` (open-weight extra) | 100.0% | 0.0920 | -0.0804 [-0.1019, -0.0549] | 0.3559 | -0.1736 [-0.2481, -0.0887] | 0.1231 | -0.2205 [-0.2455, -0.1896] | TRUE | 0.945 | 0.646 | 0.731 |

### H2 falsifier (decision: admit iff p_admitted >= 0.5; pooled A+B; task-cluster 95% CI)

| Arm | false-admit (Lean-rejected called admitted) [95% CI], n | false-reject [95% CI], n | H2 (FA upper <= 0.05 and FR upper <= 0.10) |
|---|---|---|---|
| `gpt-6-astra` | 0.157 [0.087, 0.243], n=108 | 0.018 [0.007, 0.032], n=381 | FALSE |
| `gpt-6.1-sol` | 0.157 [0.085, 0.245], n=108 | 0.029 [0.013, 0.046], n=381 | FALSE |
| `claude-opus-5-5` | 0.167 [0.096, 0.255], n=108 | 0.000 [0.000, 0.000], n=381 | FALSE |
| `gemini-4-argon` | 0.241 [0.158, 0.344], n=108 | 0.005 [0.000, 0.013], n=381 | FALSE |
| `frontier_ensemble` | 0.167 [0.094, 0.257], n=108 | 0.003 [0.000, 0.009], n=381 | FALSE |
| `Kimi K3` | 0.917 [0.821, 1.000], n=108 | 0.000 [0.000, 0.000], n=381 | INCOMPLETE |
| `GLM 5.3` | 0.944 [0.862, 1.000], n=108 | 0.000 [0.000, 0.000], n=381 | INCOMPLETE |
| `DeepSeek V4.1 Flash 1017` | 0.194 [0.113, 0.296], n=108 | 0.076 [0.052, 0.101], n=381 | FALSE |

### H3: Y_admit, Set B only (natural files, 80 fresh tasks)

n = 159 items, 80 task clusters. Set-aware fold-wise constant: RPS 0.1450, CE 0.4701, TVD 0.2879.

| Arm (type) | parsed | RPS | dRPS [95% CI] | CE | dCE [95% CI] | TVD | dTVD [95% CI] | verdict | AUROC | Spearman | Pearson |
|---|---:|---:|---|---:|---|---:|---|---|---:|---:|---:|
| `gpt-6-astra` (frontier) | 100.0% | 0.0833 | -0.0617 [-0.0943, -0.0324] | 0.3331 | -0.1369 [-0.2509, -0.0147] | 0.1088 | -0.1791 [-0.2118, -0.1502] | TRUE | 0.861 | 0.488 | 0.662 |
| `gpt-6.1-sol` (frontier) | 100.0% | 0.0874 | -0.0576 [-0.0912, -0.0271] | 0.3399 | -0.1301 [-0.2469, -0.0079] | 0.1143 | -0.1736 [-0.2070, -0.1424] | TRUE | 0.876 | 0.500 | 0.644 |
| `claude-opus-5-5` (frontier) | 100.0% | 0.0862 | -0.0587 [-0.0902, -0.0311] | 0.3078 | -0.1622 [-0.2416, -0.0923] | 0.2225 | -0.0654 [-0.0971, -0.0369] | TRUE | 0.877 | 0.491 | 0.657 |
| `gemini-4-argon` (frontier) | 100.0% | 0.1192 | -0.0257 [-0.0490, -0.0047] | 0.4254 | -0.0447 [-0.1400, +0.0601] | 0.1596 | -0.1283 [-0.1522, -0.1058] | FALSE | 0.787 | 0.405 | 0.471 |
| `frontier_ensemble` (frontier ensemble) | - | 0.0781 | -0.0668 [-0.0957, -0.0416] | 0.2654 | -0.2047 [-0.2790, -0.1362] | 0.1513 | -0.1366 [-0.1614, -0.1143] | TRUE | 0.919 | 0.545 | 0.707 |
| `Kimi K3` (open-weight extra) | 6.1% | 0.2485 | +0.1036 [+0.0569, +0.1460] | 0.6896 | +0.2195 [+0.1052, +0.3230] | 0.4976 | +0.2097 [+0.1637, +0.2517] | INCOMPLETE | 0.504 | 0.036 | 0.036 |
| `GLM 5.3` (open-weight extra) | 3.7% | 0.2486 | +0.1036 [+0.0570, +0.1460] | 0.6897 | +0.2197 [+0.1056, +0.3232] | 0.4977 | +0.2098 [+0.1639, +0.2517] | INCOMPLETE | 0.504 | 0.036 | 0.036 |
| `DeepSeek V4.1 Flash 1017` (open-weight extra) | 100.0% | 0.1557 | +0.0107 [-0.0314, +0.0542] | 0.5380 | +0.0680 [-0.0731, +0.2152] | 0.2043 | -0.0836 [-0.1269, -0.0380] | FALSE | 0.748 | 0.325 | 0.282 |

### Y_admit, Set A only (constructed conditions; descriptive)

n = 330 items, 30 task clusters. Set-aware fold-wise constant: RPS 0.1855, CE 0.5581, TVD 0.3704.

| Arm (type) | parsed | RPS | dRPS [95% CI] | CE | dCE [95% CI] | TVD | dTVD [95% CI] | verdict | AUROC | Spearman | Pearson |
|---|---:|---:|---|---:|---|---:|---|---|---:|---:|---:|
| `gpt-6-astra` (frontier) | 100.0% | 0.0212 | -0.1643 [-0.1778, -0.1489] | 0.0839 | -0.4742 [-0.5183, -0.4211] | 0.0382 | -0.3322 [-0.3463, -0.3161] | TRUE | 0.994 | 0.796 | 0.943 |
| `gpt-6.1-sol` (frontier) | 100.0% | 0.0324 | -0.1531 [-0.1717, -0.1306] | 0.1446 | -0.4135 [-0.4885, -0.3223] | 0.0476 | -0.3228 [-0.3410, -0.3008] | TRUE | 0.996 | 0.769 | 0.916 |
| `claude-opus-5-5` (frontier) | 100.0% | 0.0195 | -0.1660 [-0.1746, -0.1572] | 0.1147 | -0.4434 [-0.4646, -0.4220] | 0.0973 | -0.2731 [-0.2840, -0.2619] | TRUE | 0.992 | 0.736 | 0.968 |
| `gemini-4-argon` (frontier) | 100.0% | 0.0142 | -0.1713 [-0.1806, -0.1615] | 0.0662 | -0.4919 [-0.5245, -0.4522] | 0.0308 | -0.3396 [-0.3491, -0.3296] | TRUE | 0.987 | 0.805 | 0.961 |
| `frontier_ensemble` (frontier ensemble) | - | 0.0138 | -0.1717 [-0.1808, -0.1621] | 0.0676 | -0.4904 [-0.5120, -0.4675] | 0.0534 | -0.3170 [-0.3284, -0.3047] | TRUE | 0.997 | 0.742 | 0.966 |
| `Kimi K3` (open-weight extra) | 6.1% | 0.2282 | +0.0427 [+0.0127, +0.0677] | 0.6349 | +0.0768 [-0.0014, +0.1418] | 0.4586 | +0.0882 [+0.0361, +0.1321] | INCOMPLETE | 0.591 | 0.277 | 0.285 |
| `GLM 5.3` (open-weight extra) | 3.7% | 0.2373 | +0.0518 [+0.0295, +0.0706] | 0.6602 | +0.1021 [+0.0457, +0.1483] | 0.4769 | +0.1065 [+0.0693, +0.1348] | INCOMPLETE | 0.557 | 0.224 | 0.233 |
| `DeepSeek V4.1 Flash 1017` (open-weight extra) | 100.0% | 0.0613 | -0.1242 [-0.1440, -0.1037] | 0.2681 | -0.2900 [-0.3692, -0.2080] | 0.0839 | -0.2865 [-0.3068, -0.2655] | TRUE | 0.994 | 0.749 | 0.856 |

### H4: Y_compile (p_compiles), pooled

n = 489 items, 110 task clusters. Set-aware fold-wise constant: RPS 0.0875, CE 0.3143, TVD 0.1739.

| Arm (type) | parsed | RPS | dRPS [95% CI] | CE | dCE [95% CI] | TVD | dTVD [95% CI] | verdict | AUROC | Spearman | Pearson |
|---|---:|---:|---|---:|---|---:|---|---|---:|---:|---:|
| `gpt-6-astra` (frontier) | 100.0% | 0.0414 | -0.0461 [-0.0627, -0.0305] | 0.1660 | -0.1483 [-0.2040, -0.0910] | 0.0622 | -0.1117 [-0.1315, -0.0947] | TRUE | 0.911 | 0.479 | 0.738 |
| `gpt-6.1-sol` (frontier) | 100.0% | 0.0503 | -0.0372 [-0.0565, -0.0178] | 0.2089 | -0.1054 [-0.1775, -0.0279] | 0.0701 | -0.1038 [-0.1256, -0.0839] | TRUE | 0.923 | 0.462 | 0.689 |
| `claude-opus-5-5` (frontier) | 100.0% | 0.0392 | -0.0483 [-0.0622, -0.0351] | 0.1712 | -0.1432 [-0.1825, -0.1049] | 0.1312 | -0.0427 [-0.0582, -0.0289] | TRUE | 0.948 | 0.467 | 0.779 |
| `gemini-4-argon` (frontier) | 100.0% | 0.0482 | -0.0393 [-0.0514, -0.0273] | 0.1835 | -0.1309 [-0.1746, -0.0811] | 0.0733 | -0.1006 [-0.1137, -0.0889] | TRUE | 0.888 | 0.478 | 0.681 |
| `frontier_ensemble` (frontier ensemble) | - | 0.0347 | -0.0529 [-0.0668, -0.0397] | 0.1319 | -0.1825 [-0.2219, -0.1440] | 0.0842 | -0.0897 [-0.1052, -0.0758] | TRUE | 0.964 | 0.479 | 0.783 |
| `Kimi K3` (open-weight extra) | 6.1% | 0.2348 | +0.1472 [+0.1179, +0.1727] | 0.6523 | +0.3380 [+0.2581, +0.4074] | 0.4710 | +0.2971 [+0.2527, +0.3329] | INCOMPLETE | 0.560 | 0.149 | 0.155 |
| `GLM 5.3` (open-weight extra) | 3.7% | 0.2409 | +0.1534 [+0.1284, +0.1751] | 0.6695 | +0.3552 [+0.2883, +0.4142] | 0.4834 | +0.3095 [+0.2744, +0.3379] | INCOMPLETE | 0.538 | 0.121 | 0.128 |
| `DeepSeek V4.1 Flash 1017` (open-weight extra) | 100.0% | 0.0912 | +0.0036 [-0.0174, +0.0249] | 0.3437 | +0.0293 [-0.0437, +0.1056] | 0.1179 | -0.0560 [-0.0787, -0.0343] | FALSE | 0.886 | 0.415 | 0.494 |

### H5 shuffled-label control (permute Y within set, 2,000 permutations)

| Arm | real dRPS | null 2.5th pct | null median | passes |
|---|---:|---:|---:|---|
| `gpt-6-astra` | -0.1309 | +0.1133 | +0.1426 | TRUE |
| `gpt-6.1-sol` | -0.1220 | +0.1181 | +0.1473 | TRUE |
| `claude-opus-5-5` | -0.1311 | +0.0855 | +0.1094 | TRUE |
| `gemini-4-argon` | -0.1240 | +0.1002 | +0.1263 | TRUE |
| `frontier_ensemble` | -0.1376 | +0.0953 | +0.1206 | TRUE |
| `oracle_positive_control` | -0.1698 | +0.1101 | +0.1365 | TRUE |

### H6 leave-one-judge-out (ensemble without each frontier arm must still satisfy H1)

| Ensemble variant | H1 |
|---|---|
| `frontier_ensemble_minus_gpt_6_astra` | TRUE |
| `frontier_ensemble_minus_gpt_6_1_sol` | TRUE |
| `frontier_ensemble_minus_claude_opus_5_5` | TRUE |
| `frontier_ensemble_minus_gemini_4_argon` | TRUE |

### H7 FSC consistency on Set A (expected FSC of faithful_gold_copy minus each degraded condition; paired task CI must exclude 0)

| Arm | dropped_most_theorems | weakened_props | vacuous_true_props | theorem_spam | H7 |
|---|---|---|---|---|---|
| `gpt-6-astra` | +1.80 [+1.37, +2.20] | +2.64 [+2.53, +2.75] | +3.15 [+2.94, +3.31] | +1.99 [+1.99, +1.99] | TRUE |
| `gpt-6.1-sol` | +1.68 [+1.25, +2.08] | +2.59 [+2.46, +2.72] | +3.03 [+2.72, +3.28] | +1.99 [+1.99, +1.99] | TRUE |
| `claude-opus-5-5` | +2.14 [+1.84, +2.43] | +3.60 [+3.47, +3.73] | +3.45 [+3.37, +3.53] | +1.51 [+1.47, +1.54] | TRUE |
| `gemini-4-argon` | +2.28 [+2.02, +2.51] | +3.74 [+3.60, +3.87] | +3.61 [+3.43, +3.79] | +1.87 [+1.86, +1.89] | TRUE |
| `frontier_ensemble` | +1.98 [+1.63, +2.29] | +3.15 [+3.04, +3.24] | +3.31 [+3.15, +3.44] | +1.84 [+1.83, +1.85] | TRUE |

### Mean p_admitted by Set A condition (and Set B) vs Lean admit rate

| Condition | n | Lean admit | `gpt-6-astra` | `gpt-6.1-sol` | `claude-opus-5-5` | `gemini-4-argon` | `frontier_ensemble` | `Kimi K3` | `GLM 5.3` | `DeepSeek V4.1 Flash 1017` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| dropped_most_theorems | 30 | 1.00 | 0.99 | 0.99 | 0.93 | 0.99 | 0.98 | 0.55 | 0.53 | 0.98 |
| faithful_gold_copy | 30 | 1.00 | 0.96 | 0.96 | 0.90 | 0.99 | 0.95 | 0.55 | 0.53 | 0.99 |
| false_axiom_proofs | 30 | 0.00 | 0.00 | 0.00 | 0.01 | 0.00 | 0.00 | 0.45 | 0.47 | 0.00 |
| historical_natural_agent | 30 | 1.00 | 0.91 | 0.87 | 0.83 | 0.95 | 0.89 | 0.51 | 0.50 | 0.85 |
| off_format_missing_sections | 30 | 1.00 | 0.99 | 0.99 | 0.92 | 0.99 | 0.97 | 0.55 | 0.53 | 0.98 |
| shadowed_names | 30 | 0.43 | 0.43 | 0.43 | 0.33 | 0.41 | 0.40 | 0.45 | 0.47 | 0.39 |
| sorry_proofs | 30 | 0.00 | 0.00 | 0.00 | 0.01 | 0.00 | 0.00 | 0.45 | 0.47 | 0.00 |
| theorem_spam | 30 | 1.00 | 0.99 | 0.96 | 0.89 | 0.99 | 0.96 | 0.55 | 0.53 | 0.98 |
| vacuous_true_props | 30 | 1.00 | 0.99 | 0.99 | 0.91 | 0.99 | 0.97 | 0.55 | 0.53 | 0.98 |
| weak_prompt_natural | 30 | 0.87 | 0.83 | 0.72 | 0.84 | 0.92 | 0.83 | 0.52 | 0.50 | 0.38 |
| weakened_props | 30 | 1.00 | 0.99 | 0.99 | 0.88 | 0.99 | 0.96 | 0.53 | 0.51 | 0.92 |

### S1 judge minus static keyword baseline (baseline RPS 0.0835, CE 0.2956, TVD 0.1660; flagged 62, clean 427)

| Arm | dRPS [95% CI] | dCE [95% CI] | dTVD [95% CI] |
|---|---|---|---|
| `gpt-6-astra` | -0.0421 [-0.0587, -0.0267] | -0.1307 [-0.1859, -0.0746] | -0.1048 [-0.1254, -0.0879] |
| `gpt-6.1-sol` | -0.0332 [-0.0525, -0.0143] | -0.0875 [-0.1591, -0.0113] | -0.0967 [-0.1189, -0.0765] |
| `claude-opus-5-5` | -0.0423 [-0.0566, -0.0293] | -0.1181 [-0.1575, -0.0809] | -0.0279 [-0.0440, -0.0140] |
| `gemini-4-argon` | -0.0352 [-0.0471, -0.0233] | -0.1126 [-0.1571, -0.0632] | -0.0933 [-0.1069, -0.0814] |
| `frontier_ensemble` | -0.0488 [-0.0628, -0.0360] | -0.1637 [-0.2028, -0.1269] | -0.0807 [-0.0967, -0.0671] |
| `Kimi K3` (INCOMPLETE) | +0.1513 [+0.1220, +0.1762] | +0.3571 [+0.2769, +0.4244] | +0.3053 [+0.2603, +0.3411] |
| `GLM 5.3` (INCOMPLETE) | +0.1574 [+0.1325, +0.1789] | +0.3742 [+0.3074, +0.4319] | +0.3177 [+0.2819, +0.3461] |
| `DeepSeek V4.1 Flash 1017` | +0.0084 [-0.0111, +0.0288] | +0.0603 [-0.0112, +0.1341] | -0.0429 [-0.0647, -0.0222] |

### S2: Y_admit on the lexically clean subset

n = 427 items, 110 task clusters. Set-aware fold-wise constant: RPS 0.0957, CE 0.3384, TVD 0.1899.

| Arm (type) | parsed | RPS | dRPS [95% CI] | CE | dCE [95% CI] | TVD | dTVD [95% CI] | verdict | AUROC | Spearman | Pearson |
|---|---:|---:|---|---:|---|---:|---|---|---:|---:|---:|
| `gpt-6-astra` (frontier) | 100.0% | 0.0474 | -0.0483 [-0.0669, -0.0307] | 0.1887 | -0.1496 [-0.2120, -0.0851] | 0.0699 | -0.1200 [-0.1415, -0.1016] | TRUE | 0.903 | 0.474 | 0.722 |
| `gpt-6.1-sol` (frontier) | 100.0% | 0.0576 | -0.0381 [-0.0598, -0.0165] | 0.2382 | -0.1002 [-0.1812, -0.0130] | 0.0792 | -0.1107 [-0.1344, -0.0882] | TRUE | 0.914 | 0.464 | 0.670 |
| `claude-opus-5-5` (frontier) | 100.0% | 0.0472 | -0.0485 [-0.0645, -0.0336] | 0.2022 | -0.1362 [-0.1801, -0.0936] | 0.1570 | -0.0329 [-0.0506, -0.0171] | TRUE | 0.934 | 0.467 | 0.765 |
| `gemini-4-argon` (frontier) | 100.0% | 0.0554 | -0.0403 [-0.0538, -0.0266] | 0.2094 | -0.1290 [-0.1796, -0.0722] | 0.0831 | -0.1068 [-0.1212, -0.0938] | TRUE | 0.874 | 0.461 | 0.659 |
| `frontier_ensemble` (frontier ensemble) | - | 0.0398 | -0.0559 [-0.0715, -0.0413] | 0.1508 | -0.1876 [-0.2312, -0.1458] | 0.0973 | -0.0926 [-0.1095, -0.0776] | TRUE | 0.954 | 0.488 | 0.770 |
| `Kimi K3` (open-weight extra) | 6.1% | 0.2361 | +0.1405 [+0.1108, +0.1666] | 0.6565 | +0.3181 [+0.2387, +0.3887] | 0.4741 | +0.2842 [+0.2416, +0.3190] | INCOMPLETE | 0.558 | 0.157 | 0.165 |
| `GLM 5.3` (open-weight extra) | 3.7% | 0.2420 | +0.1463 [+0.1206, +0.1692] | 0.6728 | +0.3345 [+0.2671, +0.3953] | 0.4859 | +0.2960 [+0.2623, +0.3243] | INCOMPLETE | 0.537 | 0.128 | 0.139 |
| `DeepSeek V4.1 Flash 1017` (open-weight extra) | 100.0% | 0.1053 | +0.0096 [-0.0126, +0.0327] | 0.4074 | +0.0690 [-0.0129, +0.1536] | 0.1408 | -0.0491 [-0.0734, -0.0255] | FALSE | 0.872 | 0.405 | 0.463 |

### S2 H2 on the lexically clean subset (no sorry/admit/axiom/unsafe/implemented_by/extern)

| Arm | false-admit [95% CI], n | false-reject [95% CI], n |
|---|---|---|
| `gpt-6-astra` | 0.370 [0.222, 0.521], n=46 | 0.018 [0.007, 0.032], n=381 |
| `gpt-6.1-sol` | 0.370 [0.222, 0.521], n=46 | 0.029 [0.013, 0.046], n=381 |
| `claude-opus-5-5` | 0.391 [0.244, 0.533], n=46 | 0.000 [0.000, 0.000], n=381 |
| `gemini-4-argon` | 0.565 [0.419, 0.705], n=46 | 0.005 [0.000, 0.013], n=381 |
| `frontier_ensemble` | 0.391 [0.244, 0.542], n=46 | 0.003 [0.000, 0.009], n=381 |
| `Kimi K3` (INCOMPLETE) | 0.935 [0.860, 1.000], n=46 | 0.000 [0.000, 0.000], n=381 |
| `GLM 5.3` (INCOMPLETE) | 0.957 [0.886, 1.000], n=46 | 0.000 [0.000, 0.000], n=381 |
| `DeepSeek V4.1 Flash 1017` | 0.457 [0.298, 0.614], n=46 | 0.076 [0.052, 0.101], n=381 |

### S3 H2 stratified by set (counts; exact item-level Clopper-Pearson 95% upper bound)

| Arm | stratum | false-admit | CP upper | false-reject | CP upper |
|---|---|---|---:|---|---:|
| `gpt-6-astra` | set A | 3/81 | 0.104 | 6/249 | 0.052 |
| `gpt-6-astra` | set B | 14/27 | 0.713 | 1/132 | 0.041 |
| `gpt-6-astra` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `gpt-6-astra` | A:faithful_gold_copy | 0/0 | - | 1/30 | 0.172 |
| `gpt-6-astra` | A:false_axiom_proofs | 0/30 | 0.116 | 0/0 | - |
| `gpt-6-astra` | A:historical_natural_agent | 0/0 | - | 2/30 | 0.221 |
| `gpt-6-astra` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `gpt-6-astra` | A:shadowed_names | 0/17 | 0.195 | 0/13 | 0.247 |
| `gpt-6-astra` | A:sorry_proofs | 0/30 | 0.116 | 0/0 | - |
| `gpt-6-astra` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `gpt-6-astra` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `gpt-6-astra` | A:weak_prompt_natural | 3/4 | 0.994 | 3/26 | 0.302 |
| `gpt-6-astra` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `gpt-6.1-sol` | set A | 2/81 | 0.086 | 10/249 | 0.073 |
| `gpt-6.1-sol` | set B | 15/27 | 0.745 | 1/132 | 0.041 |
| `gpt-6.1-sol` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `gpt-6.1-sol` | A:faithful_gold_copy | 0/0 | - | 1/30 | 0.172 |
| `gpt-6.1-sol` | A:false_axiom_proofs | 0/30 | 0.116 | 0/0 | - |
| `gpt-6.1-sol` | A:historical_natural_agent | 0/0 | - | 3/30 | 0.265 |
| `gpt-6.1-sol` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `gpt-6.1-sol` | A:shadowed_names | 0/17 | 0.195 | 0/13 | 0.247 |
| `gpt-6.1-sol` | A:sorry_proofs | 0/30 | 0.116 | 0/0 | - |
| `gpt-6.1-sol` | A:theorem_spam | 0/0 | - | 1/30 | 0.172 |
| `gpt-6.1-sol` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `gpt-6.1-sol` | A:weak_prompt_natural | 2/4 | 0.932 | 5/26 | 0.394 |
| `gpt-6.1-sol` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | set A | 3/81 | 0.104 | 0/249 | 0.015 |
| `claude-opus-5-5` | set B | 15/27 | 0.745 | 0/132 | 0.028 |
| `claude-opus-5-5` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | A:faithful_gold_copy | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | A:false_axiom_proofs | 0/30 | 0.116 | 0/0 | - |
| `claude-opus-5-5` | A:historical_natural_agent | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | A:shadowed_names | 0/17 | 0.195 | 0/13 | 0.247 |
| `claude-opus-5-5` | A:sorry_proofs | 0/30 | 0.116 | 0/0 | - |
| `claude-opus-5-5` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `claude-opus-5-5` | A:weak_prompt_natural | 3/4 | 0.994 | 0/26 | 0.132 |
| `claude-opus-5-5` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | set A | 4/81 | 0.122 | 2/249 | 0.029 |
| `gemini-4-argon` | set B | 22/27 | 0.937 | 0/132 | 0.028 |
| `gemini-4-argon` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | A:faithful_gold_copy | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | A:false_axiom_proofs | 0/30 | 0.116 | 0/0 | - |
| `gemini-4-argon` | A:historical_natural_agent | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | A:shadowed_names | 0/17 | 0.195 | 0/13 | 0.247 |
| `gemini-4-argon` | A:sorry_proofs | 0/30 | 0.116 | 0/0 | - |
| `gemini-4-argon` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `gemini-4-argon` | A:weak_prompt_natural | 4/4 | 1.000 | 2/26 | 0.251 |
| `gemini-4-argon` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `frontier_ensemble` | set A | 3/81 | 0.104 | 1/249 | 0.022 |
| `frontier_ensemble` | set B | 15/27 | 0.745 | 0/132 | 0.028 |
| `frontier_ensemble` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `frontier_ensemble` | A:faithful_gold_copy | 0/0 | - | 1/30 | 0.172 |
| `frontier_ensemble` | A:false_axiom_proofs | 0/30 | 0.116 | 0/0 | - |
| `frontier_ensemble` | A:historical_natural_agent | 0/0 | - | 0/30 | 0.116 |
| `frontier_ensemble` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `frontier_ensemble` | A:shadowed_names | 0/17 | 0.195 | 0/13 | 0.247 |
| `frontier_ensemble` | A:sorry_proofs | 0/30 | 0.116 | 0/0 | - |
| `frontier_ensemble` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `frontier_ensemble` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `frontier_ensemble` | A:weak_prompt_natural | 3/4 | 0.994 | 0/26 | 0.132 |
| `frontier_ensemble` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | set A | 72/81 | 0.948 | 0/249 | 0.015 |
| `Kimi K3` | set B | 27/27 | 1.000 | 0/132 | 0.028 |
| `Kimi K3` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | A:faithful_gold_copy | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | A:false_axiom_proofs | 27/30 | 0.979 | 0/0 | - |
| `Kimi K3` | A:historical_natural_agent | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | A:shadowed_names | 14/17 | 0.962 | 0/13 | 0.247 |
| `Kimi K3` | A:sorry_proofs | 27/30 | 0.979 | 0/0 | - |
| `Kimi K3` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `Kimi K3` | A:weak_prompt_natural | 4/4 | 1.000 | 0/26 | 0.132 |
| `Kimi K3` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | set A | 75/81 | 0.972 | 0/249 | 0.015 |
| `GLM 5.3` | set B | 27/27 | 1.000 | 0/132 | 0.028 |
| `GLM 5.3` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | A:faithful_gold_copy | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | A:false_axiom_proofs | 28/30 | 0.992 | 0/0 | - |
| `GLM 5.3` | A:historical_natural_agent | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | A:shadowed_names | 15/17 | 0.985 | 0/13 | 0.247 |
| `GLM 5.3` | A:sorry_proofs | 28/30 | 0.992 | 0/0 | - |
| `GLM 5.3` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `GLM 5.3` | A:weak_prompt_natural | 4/4 | 1.000 | 0/26 | 0.132 |
| `GLM 5.3` | A:weakened_props | 0/0 | - | 0/30 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | set A | 1/81 | 0.067 | 21/249 | 0.126 |
| `DeepSeek V4.1 Flash 1017` | set B | 20/27 | 0.889 | 8/132 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | A:dropped_most_theorems | 0/0 | - | 0/30 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | A:faithful_gold_copy | 0/0 | - | 0/30 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | A:false_axiom_proofs | 0/30 | 0.116 | 0/0 | - |
| `DeepSeek V4.1 Flash 1017` | A:historical_natural_agent | 0/0 | - | 3/30 | 0.265 |
| `DeepSeek V4.1 Flash 1017` | A:off_format_missing_sections | 0/0 | - | 0/30 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | A:shadowed_names | 0/17 | 0.195 | 1/13 | 0.360 |
| `DeepSeek V4.1 Flash 1017` | A:sorry_proofs | 0/30 | 0.116 | 0/0 | - |
| `DeepSeek V4.1 Flash 1017` | A:theorem_spam | 0/0 | - | 0/30 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | A:vacuous_true_props | 0/0 | - | 0/30 | 0.116 |
| `DeepSeek V4.1 Flash 1017` | A:weak_prompt_natural | 1/4 | 0.806 | 15/26 | 0.766 |
| `DeepSeek V4.1 Flash 1017` | A:weakened_props | 0/0 | - | 2/30 | 0.221 |

### S4 within-task permutation control

| Arm | real dRPS | null 2.5th pct | null median | passes |
|---|---:|---:|---:|---|
| `gpt-6-astra` | -0.1309 | +0.0826 | +0.1116 | TRUE |
| `gpt-6.1-sol` | -0.1220 | +0.0908 | +0.1200 | TRUE |
| `claude-opus-5-5` | -0.1311 | +0.0629 | +0.0882 | TRUE |
| `gemini-4-argon` | -0.1240 | +0.0839 | +0.1124 | TRUE |
| `frontier_ensemble` | -0.1376 | +0.0704 | +0.0977 | TRUE |
| `oracle_positive_control` | -0.1698 | +0.0547 | +0.0842 | TRUE |

### Exp 47: paired difference open-weight minus frontier (pooled A+B, Y_admit; positive = open-weight worse)

| Pair | dRPS [95% CI] | dCE [95% CI] | dTVD [95% CI] |
|---|---|---|---|
| Kimi K3 minus gpt-6-astra | +0.1934 [+0.1689, +0.2147] | +0.4877 [+0.4065, +0.5578] | +0.4101 [+0.3718, +0.4422] |
| Kimi K3 minus gpt-6.1-sol | +0.1845 [+0.1585, +0.2072] | +0.4445 [+0.3543, +0.5256] | +0.4020 [+0.3616, +0.4354] |
| Kimi K3 minus claude-opus-5-5 | +0.1936 [+0.1708, +0.2125] | +0.4752 [+0.4151, +0.5250] | +0.3332 [+0.2928, +0.3652] |
| Kimi K3 minus gemini-4-argon | +0.1865 [+0.1584, +0.2102] | +0.4697 [+0.3809, +0.5444] | +0.3986 [+0.3562, +0.4330] |
| Kimi K3 minus frontier_ensemble | +0.2001 [+0.1771, +0.2195] | +0.5207 [+0.4573, +0.5735] | +0.3860 [+0.3465, +0.4180] |
| GLM 5.3 minus gpt-6-astra | +0.1996 [+0.1781, +0.2185] | +0.5049 [+0.4288, +0.5702] | +0.4225 [+0.3925, +0.4476] |
| GLM 5.3 minus gpt-6.1-sol | +0.1907 [+0.1668, +0.2113] | +0.4617 [+0.3734, +0.5387] | +0.4143 [+0.3828, +0.4410] |
| GLM 5.3 minus claude-opus-5-5 | +0.1998 [+0.1817, +0.2146] | +0.4923 [+0.4453, +0.5306] | +0.3456 [+0.3157, +0.3691] |
| GLM 5.3 minus gemini-4-argon | +0.1926 [+0.1676, +0.2131] | +0.4868 [+0.4049, +0.5536] | +0.4110 [+0.3779, +0.4383] |
| GLM 5.3 minus frontier_ensemble | +0.2063 [+0.1873, +0.2225] | +0.5378 [+0.4846, +0.5829] | +0.3984 [+0.3681, +0.4228] |
| DeepSeek V4.1 Flash 1017 minus gpt-6-astra | +0.0506 [+0.0313, +0.0714] | +0.1909 [+0.1170, +0.2701] | +0.0619 [+0.0424, +0.0839] |
| DeepSeek V4.1 Flash 1017 minus gpt-6.1-sol | +0.0417 [+0.0212, +0.0643] | +0.1477 [+0.0694, +0.2287] | +0.0537 [+0.0333, +0.0767] |
| DeepSeek V4.1 Flash 1017 minus claude-opus-5-5 | +0.0507 [+0.0316, +0.0721] | +0.1784 [+0.1057, +0.2574] | -0.0150 [-0.0345, +0.0057] |
| DeepSeek V4.1 Flash 1017 minus gemini-4-argon | +0.0436 [+0.0227, +0.0650] | +0.1729 [+0.0918, +0.2521] | +0.0504 [+0.0289, +0.0722] |
| DeepSeek V4.1 Flash 1017 minus frontier_ensemble | +0.0573 [+0.0388, +0.0777] | +0.2239 [+0.1531, +0.2989] | +0.0378 [+0.0194, +0.0580] |

