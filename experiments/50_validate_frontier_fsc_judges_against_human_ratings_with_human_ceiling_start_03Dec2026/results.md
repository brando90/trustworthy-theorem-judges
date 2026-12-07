# Exp 50 results: zero-fit frontier FSC judges vs the human FSC ratings (Stage A)

**As of:** Thu 12-03-2026 08:32 PT. **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot. **PREREG:** [PREREG.md](PREREG.md), committed in 6ff4578 before any analysis. **Google Doc:** <https://docs.google.com/document/d/1RESTutskRPcEefBp5U-fLo1LVngXvml54b4N7kaH0RY/edit>. **Status:** Stage A is complete. An independent self-recompute matches every point estimate. The multi-model Mega QA and Stage B (fresh API calls, adding gpt-6.1-sol) are **not run yet**: skampere1, which hosts the model lanes and the keys, is reachable only through Brando's Mac, and the Mac was offline from 08:24 PT.

> **Reframed 12-03-2026 08:33 PT (see [AMENDMENT_01_seeded_spec_defects_PLAN.md](AMENDMENT_01_seeded_spec_defects_PLAN.md)):** Brando corrected the question. Exp 50's headline is now whether the judge catches seeded spec defects (false or vacuous, weakened, dropped property). The Stage A numbers below remain valid but are **secondary human-FSC context**, not the Exp 50 headline. The original Stage B is cancelled.

## Bottom line (Stage A, human-FSC context)

- **Do the judges track the human FSC ratings? Yes, for 2 of 3 frontier judges and for the ensemble.** H1 is TRUE for gemini-4-argon-high, claude-opus-5-5-high and the ensemble. Each lowers the proper-score error against the human FSC labels by about 45% relative to the set-aware constant:
  - ΔRPS -0.040 to -0.042, with every CI below 0;
  - ΔCE -0.29, with every CI below 0;
  - Spearman 0.80 to 0.85.
  - H1 is FALSE for gpt-6-astra (Codex CLI): ΔRPS -0.017 [-0.046, +0.012], and ΔCE +0.075.
- **Are they within the human inter-rater ceiling? Not shown: H2 is FALSE for every arm under the pre-registered rule.** Against a leave-one-rating-out human, the argon, opus and ensemble point estimates are slightly *better* than a held-out human on RPS (-0.003 to -0.005). But the upper CI bounds (+0.013 to +0.015) exceed the pre-registered +0.01 non-inferiority margin.
  - Honest reading: the judges are statistically indistinguishable from a held-out human on RPS. They are not proven within the margin, and not better.
  - The result flips by set:
    - New set: the ensemble beats a held-out human, -0.021 [-0.035, -0.008].
    - Old set: it is worse, though not significantly, +0.020 [-0.017, +0.060].
    - gpt-6-astra is significantly worse than a human on the old set, +0.066 [+0.015, +0.123].
- **Calibration (H3): TRUE for claude-opus-5-5-high and the ensemble.** Bias -0.02 and +0.07 points; slope 1.04 and 0.98, with CIs containing 1.
  - FALSE for gemini-4-argon-high: the slope is 1.00, but the bias CI [-0.04, +0.26] crosses the ±0.25 band.
  - FALSE for gpt-6-astra: slope 0.81 [0.62, 0.96].
- **Trustworthy FSC judge, overall?** Not yet. The best zero-fit frontier judges beat the constant and roughly match one held-out human, but no arm passes the pre-registered ceiling test. The old (harder) set is where they fall behind humans. No blind prospective test has been run, and the sealed Wave-2 is untouched.
- **Spend:** $0. Stage A made no model calls; it scores the committed Exp 28 forecasts. Stage B has made no calls yet.

## Key numbers (175 items, 50 tasks, 449 ratings; paired task-cluster bootstrap within set, 10,000 draws, seed 20261203)

Arms and the model and harness behind each:

| Arm | Model | Harness |
|---|---|---|
| `A_argon` | gemini-4-argon-high | Antigravity CLI, Exp 28 `H4` zero-demo prompt, 11-26-2026 |
| `A_opus` | claude-opus-5-5-high | Antigravity CLI, plus 10 items via Claude Code CLI |
| `A_astra` | gpt-6-astra high | Codex CLI |
| `A_ens` | equal-weight mean of the three | - |

**H1, against the set-aware constant (item-histogram scoring).** The constant scores RPS 0.0886 and CE 1.296.

| Arm | RPS | ΔRPS [95% CI] | CE | ΔCE [95% CI] | ΔTVD [95% CI] | H1 |
|---|---|---|---|---|---|---|
| A_argon | 0.0465 | -0.0421 [-0.0711, -0.0142] | 1.003 | -0.292 [-0.510, -0.074] | -0.152 [-0.212, -0.093] | **TRUE** |
| A_opus | 0.0486 | -0.0400 [-0.0674, -0.0128] | 1.007 | -0.289 [-0.486, -0.099] | -0.105 [-0.161, -0.050] | **TRUE** |
| A_astra | 0.0719 | -0.0168 [-0.0464, +0.0119] | 1.371 | +0.075 [-0.193, +0.343] | -0.118 [-0.180, -0.060] | FALSE |
| A_ens | 0.0480 | -0.0406 [-0.0684, -0.0132] | 1.006 | -0.290 [-0.499, -0.079] | -0.141 [-0.197, -0.086] | **TRUE** |

- ΔRPS by set:
  - Old set: argon -0.050 [-0.108, +0.007], opus -0.052 [-0.106, +0.001], astra +0.002, ensemble -0.044 [-0.099, +0.013]. All CIs cross 0.
  - New set: every arm below 0, e.g. ensemble -0.038 [-0.063, -0.017].

**H2, against the leave-one-rating-out human (held-out-rating scoring, λ = 0.1).**
- The LOO human itself scores RPS 0.0816 and beats the constant (0.1186): -0.037 [-0.060, -0.016]. That sanity check passes.
- The LOO human's CE (1.60) is worse than the constant's (1.30). With only 2-3 ratings per item, a single disagreeing rater is very costly in log loss. CE is therefore not a usable ceiling here, and H2 is gated on RPS as pre-registered.

| Arm | RPS | judge − human ΔRPS [95% CI] | ΔCE [95% CI] | old set ΔRPS | new set ΔRPS | H2 (upper bound ≤ +0.01) |
|---|---|---|---|---|---|---|
| A_argon | 0.0765 | -0.0051 [-0.0223, +0.0128] | -0.592 [-0.886, -0.311] | +0.014 [-0.022, +0.052] | -0.019 [-0.035, -0.006] | FALSE |
| A_opus | 0.0786 | -0.0030 [-0.0193, +0.0137] | -0.589 [-0.880, -0.311] | +0.012 [-0.023, +0.045] | -0.014 [-0.031, +0.003] | FALSE |
| A_astra | 0.1019 | +0.0203 [-0.0026, +0.0458] | -0.225 [-0.545, +0.083] | +0.066 [+0.015, +0.123] | -0.014 [-0.025, -0.004] | FALSE |
| A_ens | 0.0780 | -0.0036 [-0.0208, +0.0150] | -0.590 [-0.877, -0.311] | +0.020 [-0.017, +0.060] | -0.021 [-0.035, -0.008] | FALSE |

- Sensitivity to λ, ensemble judge minus human:
  - λ = 0: human RPS 0.0876; difference -0.0096 [-0.027, +0.009].
  - λ = 0.5: human RPS 0.0771; difference +0.0009 [-0.016, +0.018].
  - The verdict, statistically tied and not within the margin, does not depend on λ.

**H3, calibration of the expected score E against the item mean human rating.**

| Arm | Bias E-H [95% CI] | Slope [95% CI] | ECE (5 bins) | Spearman [CI] | Pearson [CI] | H3 |
|---|---|---|---|---|---|---|
| A_argon | +0.114 [-0.043, +0.264] | 0.996 [0.893, 1.105] | 0.242 | 0.848 [0.767, 0.901] | 0.864 [0.759, 0.927] | FALSE (bias band) |
| A_opus | -0.021 [-0.185, +0.142] | 1.041 [0.962, 1.146] | 0.235 | 0.804 [0.702, 0.876] | 0.854 [0.767, 0.917] | **TRUE** |
| A_astra | +0.111 [-0.086, +0.294] | 0.807 [0.617, 0.964] | 0.300 | 0.797 [0.690, 0.871] | 0.796 [0.650, 0.896] | FALSE |
| A_ens | +0.068 [-0.090, +0.228] | 0.979 [0.866, 1.097] | 0.257 | 0.842 [0.751, 0.900] | 0.854 [0.746, 0.921] | **TRUE** |

- Human reference: the rating-level Spearman of the LOO-human mean against the held-out rating is 0.852.
- Top-class reliability: opus under-predicts P(5) in the top bins (0.73 predicted vs 0.92 observed). argon and the ensemble track it more closely.

**Controls:**
- (c1) Shuffling forecasts within each set makes ΔRPS positive for every arm (+0.05 to +0.10; 0 of 1,000 permutations reach the observed value).
- (c2) The LOO human beats the constant (above).
- (c3) The in-sample oracle RPS is about 0, a lower bound only.

**Figure file missing (12-07-2026 QA):** `results/fig50_stageA.png` was never committed, so the image link was removed. The figure can be regenerated with `scripts/plot50.py A`; the plotted numbers are in `results/analysis50_stageA.json`.

## What this adds to earlier work, and caveats

- **New relative to Exps 26/27/28/36:**
  - zero-fit judges, with no head and no fold fitting;
  - paired deltas against the set-aware constant for each arm and for the ensemble;
  - the latest 11-30 ratings (449);
  - a leave-one-rating-out human ceiling on all 175 items, with the judge scored on the same held-out ratings;
  - calibration with CIs.
  - Exp 28 already reported the absolute RPS of these forecasts (0.0765, 0.0785, 0.1019 on the 11-26 ratings). That matches the held-out RPS here.
- **Caveats:**
  - **Not blind.** The `H4` prompt's four "rating conventions" were written after reading old-set rater rationales. The old set has also been analysed many times (Exps 22-45).
  - **New-set ceiling effect.** 189 of 254 new ratings are 5s, and most new items have two raters (mostly T05 and T08). The new-set "beats a human" result partly reflects a judge that spreads probability near 5 when two raters split 4/5.
  - **Mixed harnesses** in Stage A (CLI lanes). Stage B, a uniform API harness that adds gpt-6.1-sol, has not run.
  - **Rating-level scoring.** Held-out-rating RPS equals item-histogram RPS plus a within-item term (0.030) that is the same for every forecaster. So H1 and H2 are consistent.
  - **Mega QA has not run** (no model lane reachable). The independent self-recompute (`qa/self_recompute_points.py`) reproduces every point estimate exactly, and a clean-copy re-run is byte-identical (`results/repro_check.txt`).
- **Missing for a "trustworthy FSC judge" claim:**
  - a blind prospective test (sealed Wave-2, post-defense);
  - 3 or more raters per item on the new set;
  - more sub-5 new-set items;
  - Stage B on one uniform harness.
