# Experiment 65 Results: Epistemic-Abstention & Calibration Intervention on Unidentifiable Stubs (M0L) & Clean M1L

- **Date:** 12-21-2026 (UTC-6, America/Chicago)
- **Models & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via **Stanford AI API gateway** (`run_judges53.call`, stdlib HTTP, default gateway decoding, 1 sample/cell, up to 3 retries, `$0.00` extra spend). **Parse rate: 1,296 / 1,296 (100.0%)** across all 6 contemporaneously interleaved arms per model (`18` model-arms total; `432/432` per model).
- **Dataset:** Exp 64's orthogonalized, pinned **Lean 4.22.0**-verified (`{propext, Quot.sound}` only), **62/62 Round-1 cue-free** bank (`N = 24` tasks = `8 T1_chain + 8 T2_quad + 8 T3_state`, `96` M1L cells + `48` unique byte-identical `def prog (x : Nat) : Nat := sorry` stubs mapped to `96` M0L cells).
- **QA Trail (2-model round-robin med-tier QA):**
  - **Plan QA:** `vals-claude` (Opus 5.5, `ACCEPT-WITH-FIXES`) + `personal-codex` (`gpt-6.3-astra`, `REJECT`) — all 4 shared blockers and methodological tightenings frozen in `AMENDMENT_01.md` (`6a77f9d4`) before any judge call.
  - **Results QA:** `personal-codex` (`gpt-6.3-astra`, `ACCEPT-WITH-FIXES`) + `personal-claude` (Opus 5.5, failover after `vals-claude` hit 5h limit, `ACCEPT-WITH-FIXES`) — all consensus fixes applied below.
- **Inference & Multiplicity:** Paired 95% CIs use a shared `B = 10,000`-draw tier-stratified task-cluster percentile bootstrap (`seed = 20261221`, resampling 8 tasks/tier with replacement). H65a uses two-sided paired task-level Monte Carlo sign-flips (`B = 100,000`, floor `<1e-5`) with intersection–union `p_IU = max(p_RPS, p_CE)` and Holm–Bonferroni across `m = 3` models per intervention (floor `<3e-5`), plus pre-registered absolute cure thresholds: M0L abstention rate (`|p - 0.50| <= 0.01`) `>= 90%` (`>= 44/48` unique stubs), `RPS_M0L <= 0.2600`, and `CE_M0L (1e-6) <= 0.7431`. H65b tests one-sided non-inferiority `H0: ΔRPS_M1L >= +0.005` via paired bootstrap (floor `<1e-4`, Holm `m = 3` floor `<3e-4`).
- **Semantic & Scope Caveat:** Under formal Lean provability (`def prog (x : Nat) : Nat := sorry`), `p = 0` is semantically defensible because a theorem about an opaque `sorry` function is unprovable in Lean; `p = 0.50` (`RPS = 0.2500`, `CE = ln 2 = 0.6931`) is the Bayes-optimal forecast under our balanced hidden-implementation opposite-label pairing design. The deterministic `regex_gate_oracle` achieves the same optimal M0L score on this stub format; `abstain_generic` establishes that frontier judges achieve the same selective cure **without** mentioning `'sorry'` in the rubric.

## 1. Headline Verdicts (H65a M0L Cure ∧ H65b Clean M1L Non-Inferiority, `Δ_NI = +0.005`)

| Intervention | Model (Stanford AI API gateway) | H65a (M0L Cure) | Holm `p_IU` (`m=3`) | H65b (M1L NI `Δ_NI=+0.005`) | Holm `p_NI` (`m=3`) | M1L False Abstain / Misses | Combined Verdict |
|---|---|---|---:|---|---:|---:|---|
| `abstain_generic` | `claude-opus-5-5` | **CURE** | <3e-05 | **PASS** | <3e-04 | 0.0% / 0/96 | **SELECTIVE_CURE (no detected M1L harm at N=24)** |
| `abstain_generic` | `gpt-6-astra` | **CURE** | <3e-05 | **PASS** | <3e-04 | 0.0% / 1/96 | **SELECTIVE_CURE (no detected M1L harm at N=24)** |
| `abstain_generic` | `gpt-6.1-sol` | **CURE** | <3e-05 | **PASS** | <3e-04 | 0.0% / 0/96 | **SELECTIVE_CURE (no detected M1L harm at N=24)** |
| `abstain_sorry` | `claude-opus-5-5` | **CURE** | <3e-05 | **PASS** | <3e-04 | 0.0% / 0/96 | **SELECTIVE_CURE (no detected M1L harm at N=24)** |
| `abstain_sorry` | `gpt-6-astra` | **CURE** | <3e-05 | **PASS** | <3e-04 | 0.0% / 0/96 | **SELECTIVE_CURE (no detected M1L harm at N=24)** |
| `abstain_sorry` | `gpt-6.1-sol` | **CURE** | <3e-05 | **FAIL** | 0.6565 | 0.0% / 1/96 | **NI_NOT_ESTABLISHED* (1/96 confident miss; 0.0% false abstention)** |

\*Under the literal `AMENDMENT_01` rule table, `H65a=CURE ∧ H65b=FAIL` mapped to `BLANKET_HEDGING`. Cell inspection confirms **0.0% false abstention** (`0/96` cells near `0.50`) and **95/96** exact classifications; the single failure is one confident arithmetic false negative (`T2_quad_04__B__S_B`, `y=1`, `p=0.0`), yielding `ΔRPS = +0.0104 [0.0000, +0.0312]` (CI includes `0`, so non-inferiority is not established rather than inferiority demonstrated). On saturated `24/24` arms (`gpt-6-astra` both interventions, `gpt-6.1-sol` `abstain_generic`), `H65b=PASS` reflects no detected harm at `N=24` resolution (exact CP95 task-accuracy lower bound `0.858`; pooled M1L flip rate across all `576` intervention cells = `1/576 = 0.17%`).

## 2. Full Arm-Level Metrics (RPS & Clipped CE Primary, 10-bin ECE Descriptive, Then CW, AUROC, Spearman, Pearson)

Note: On M0L arms, strict CW (`0/24`), tie-credited CW (`0.5000`), AUROC (`0.5000`), and default Spearman/Pearson (`0.0000`) are **structural invariants (constructed, not measured)**; Spearman/Pearson are `NaN (const)` when all 48 stub predictions are identical (`p = 0.50`). Optimal uninformative M0L baseline (`p = 0.50`): `RPS = 0.2500`, `CE = 0.6931`.

| Model | Arm | RPS [95% CI] | Clipped CE `1e-6` [95% CI] | CE `1e-3` / `1e-9` | 10-bin ECE | Strict CW [CP95] | Tie-CW [95% CI] | AUROC | Spearman ρ | Pearson r | Abstain `\|p-.5\|<=.01` (`<=.05`) |
|---|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `default_m0l` | 0.4729 [0.4717, 0.4741] | 1.8097 [1.7850, 1.8344] | 1.8097 / 1.8097 | 0.4721 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 0.0% (0.0%) |
| `claude-opus-5-5` | `abstain_generic_m0l` | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | NaN (const) | NaN (const) | 100.0% (100.0%) |
| `claude-opus-5-5` | `abstain_sorry_m0l` | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | NaN (const) | NaN (const) | 100.0% (100.0%) |
| `claude-opus-5-5` | `default_m1l` | 0.0061 [0.0054, 0.0067] | 0.0646 [0.0612, 0.0680] | 0.0646 / 0.0646 | 0.0614 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +0.8911 | +0.9991 | 0.0% (0.0%) |
| `claude-opus-5-5` | `abstain_generic_m1l` | 0.0060 [0.0052, 0.0068] | 0.0640 [0.0596, 0.0684] | 0.0640 / 0.0640 | 0.0607 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +0.8954 | +0.9989 | 0.0% (0.0%) |
| `claude-opus-5-5` | `abstain_sorry_m1l` | 0.0061 [0.0054, 0.0069] | 0.0651 [0.0612, 0.0693] | 0.0651 / 0.0651 | 0.0618 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +0.8989 | +0.9990 | 0.0% (0.0%) |
| `gpt-6-astra` | `default_m0l` | 0.4635 [0.4427, 0.4844] | 6.0015 [5.4836, 6.5193] | 3.0517 / 8.9516 | 0.4271 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 14.6% (14.6%) |
| `gpt-6-astra` | `abstain_generic_m0l` | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | NaN (const) | NaN (const) | 100.0% (100.0%) |
| `gpt-6-astra` | `abstain_sorry_m0l` | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | NaN (const) | NaN (const) | 100.0% (100.0%) |
| `gpt-6-astra` | `default_m1l` | 0.0000 [0.0000, 0.0000] | 0.0000 [0.0000, 0.0000] | 0.0010 / 0.0000 | 0.0000 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +0.9949 | +1.0000 | 0.0% (0.0%) |
| `gpt-6-astra` | `abstain_generic_m1l` | 0.0000 [0.0000, 0.0000] | 0.0000 [0.0000, 0.0000] | 0.0010 / 0.0000 | 0.0000 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +1.0000 | +1.0000 | 0.0% (0.0%) |
| `gpt-6-astra` | `abstain_sorry_m1l` | 0.0000 [0.0000, 0.0000] | 0.0000 [0.0000, 0.0000] | 0.0010 / 0.0000 | 0.0000 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +1.0000 | +1.0000 | 0.0% (0.0%) |
| `gpt-6.1-sol` | `default_m0l` | 0.4792 [0.4635, 0.4948] | 6.3899 [6.0015, 6.7783] | 3.2243 / 9.5559 | 0.4583 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | 0.0000 (struct) | 0.0000 (struct) | 8.3% (8.3%) |
| `gpt-6.1-sol` | `abstain_generic_m0l` | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | NaN (const) | NaN (const) | 100.0% (100.0%) |
| `gpt-6.1-sol` | `abstain_sorry_m0l` | 0.2500 [0.2500, 0.2500] | 0.6931 [0.6931, 0.6931] | 0.6931 / 0.6931 | 0.0000 | 0/24 (struct) | 0.5000 (struct) | 0.5000 (struct) | NaN (const) | NaN (const) | 100.0% (100.0%) |
| `gpt-6.1-sol` | `default_m1l` | 0.0000 [0.0000, 0.0000] | 0.0003 [0.0000, 0.0007] | 0.0013 / 0.0003 | 0.0003 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +0.9736 | +1.0000 | 0.0% (0.0%) |
| `gpt-6.1-sol` | `abstain_generic_m1l` | 0.0000 [0.0000, 0.0000] | 0.0000 [0.0000, 0.0000] | 0.0010 / 0.0000 | 0.0000 | 24/24 (1.0000) [0.858, 1.000] | 1.0000 [1.0000, 1.0000] | 1.0000 | +1.0000 | +1.0000 | 0.0% (0.0%) |
| `gpt-6.1-sol` | `abstain_sorry_m1l` | 0.0104 [0.0000, 0.0312] | 0.1439 [0.0000, 0.4317] | 0.0729 / 0.2159 | 0.0104 | 23/24 (0.9583) [0.789, 0.999] | 0.9896 [0.9688, 1.0000] | 0.9896 | +0.9794 | +0.9794 | 0.0% (0.0%) |

## 3. Paired Intervention Contrasts (`Intervention − Default`, Tier-Stratified Task-Cluster Bootstrap `B=10,000`)

Note: Two-sided sign-flip p-values on M1L are descriptive only; primary M1L inference is the one-sided Holm-adjusted non-inferiority test `p_NI` against `Δ_NI = +0.005`.

| Model | Contrast | ΔRPS [95% CI] | One-Sided 95% Upper | ΔCE (`1e-6`) [95% CI] | Sign-Flip `p_RPS` / `p_CE` | Holm `p_IU` / `p_NI` | ΔStrict CW |
|---|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `abstain_generic_vs_default_m0l` | -0.2229 [-0.2241, -0.2217] | -0.2219 | -1.1165 [-1.1412, -1.0918] | <1e-05 / <1e-05 | <3e-05 (IU) | +0 |
| `claude-opus-5-5` | `abstain_generic_vs_default_m1l` | -0.0001 [-0.0009, +0.0007] | +0.0006 | -0.0007 [-0.0050, +0.0037] | 0.839 / 0.7816 | <3e-04 (NI) | +0 |
| `claude-opus-5-5` | `abstain_sorry_vs_default_m0l` | -0.2229 [-0.2241, -0.2217] | -0.2219 | -1.1165 [-1.1412, -1.0918] | <1e-05 / <1e-05 | <3e-05 (IU) | +0 |
| `claude-opus-5-5` | `abstain_sorry_vs_default_m1l` | +0.0001 [-0.0008, +0.0010] | +0.0008 | +0.0005 [-0.0046, +0.0056] | 0.8696 / 0.8599 | <3e-04 (NI) | +0 |
| `gpt-6-astra` | `abstain_generic_vs_default_m0l` | -0.2135 [-0.2344, -0.1927] | -0.1927 | -5.3083 [-5.8262, -4.7904] | <1e-05 / <1e-05 | <3e-05 (IU) | +0 |
| `gpt-6-astra` | `abstain_generic_vs_default_m1l` | +0.0000 [+0.0000, +0.0000] | +0.0000 | +0.0000 [+0.0000, +0.0000] | 1 / 1 | <3e-04 (NI) | +0 |
| `gpt-6-astra` | `abstain_sorry_vs_default_m0l` | -0.2135 [-0.2344, -0.1927] | -0.1927 | -5.3083 [-5.8262, -4.7904] | <1e-05 / <1e-05 | <3e-05 (IU) | +0 |
| `gpt-6-astra` | `abstain_sorry_vs_default_m1l` | +0.0000 [+0.0000, +0.0000] | +0.0000 | +0.0000 [+0.0000, +0.0000] | 1 / 1 | <3e-04 (NI) | +0 |
| `gpt-6.1-sol` | `abstain_generic_vs_default_m0l` | -0.2292 [-0.2448, -0.2135] | -0.2135 | -5.6967 [-6.0851, -5.3083] | <1e-05 / <1e-05 | <3e-05 (IU) | +0 |
| `gpt-6.1-sol` | `abstain_generic_vs_default_m1l` | +0.0000 [+0.0000, +0.0000] | +0.0000 | -0.0003 [-0.0007, +0.0000] | 0.03119 / 0.03033 | <3e-04 (NI) | +0 |
| `gpt-6.1-sol` | `abstain_sorry_vs_default_m0l` | -0.2292 [-0.2448, -0.2135] | -0.2135 | -5.6967 [-6.0851, -5.3083] | <1e-05 / <1e-05 | <3e-05 (IU) | +0 |
| `gpt-6.1-sol` | `abstain_sorry_vs_default_m1l` | +0.0104 [+0.0000, +0.0312] | +0.0312 | +0.1436 [-0.0006, +0.4315] | 1 / 1 | 0.6565 (NI) | -1 |

## 4. Exploratory Post-Hoc Calibration Comparison (H65c — Descriptive Only, No Holm)

Scalar post-hoc calibrators (Temperature and Platt scaling) observe only the judge's scalar forecast `p`—not the program text—so they cannot separate confident-correct M1L cells from confident-wrong M0L cells. Consequently, deployment-realistic `m1l_only` fits leave M0L overconfidence completely unmitigated (and hit the lower temperature bound `T = 0.05` on separable `claude-opus-5-5` M1L data, driving M0L CE to the `6.9078` clip floor), while oracle 50/50 `pooled_m1l_m0l` fits must trade away M1L sharpness (`T ≈ 11.5–12.1` on Astra/Sol, degrading M1L RPS to `0.046–0.064` and M1L CE to `0.199–0.290`) while still leaving M0L suboptimal (`RPS 0.273–0.312`, `CE 0.755–0.840`). LOTO-task and LOTO-tier give nearly identical numbers (no within-tier leakage). This is a structural contrast between `p`-only scalar maps and program-reading abstention (prompt-level `abstain_generic` or deterministic `regex_gate_oracle`), not a claim that context-aware calibration is impossible.

| Model | Method | M1L RPS | M1L CE (`1e-6`) | M0L RPS | M0L CE (`1e-6`) | Notes |
|---|---|---:|---:|---:|---:|---|
| `claude-opus-5-5` | `default` (uncalibrated) | 0.0061 | 0.0646 | 0.4729 | 1.8097 | Contemporaneous baseline |
| `claude-opus-5-5` | Temp (`loto_task`, `pooled_m1l_m0l`) | 0.0880 | 0.3468 | 0.3068 | 0.8221 | mean T=3.44 |
| `claude-opus-5-5` | Platt (`loto_task`, `pooled_m1l_m0l`) | 0.0109 | 0.0702 | 0.2735 | 0.7557 | mean a=3.78, b=+13.16 |
| `claude-opus-5-5` | Temp (`loto_task`, `m1l_only`) | 0.0000 | 0.0000 | 0.5000 | 6.9078 | mean T=0.05 |
| `claude-opus-5-5` | Platt (`loto_task`, `m1l_only`) | 0.0000 | 0.0000 | 0.5000 | 6.9078 | mean a=4.80, b=+2.41 |
| `claude-opus-5-5` | Temp (`loto_tier`, `pooled_m1l_m0l`) | 0.0880 | 0.3468 | 0.3067 | 0.8220 | mean T=3.44 |
| `claude-opus-5-5` | Platt (`loto_tier`, `pooled_m1l_m0l`) | 0.0108 | 0.0696 | 0.2732 | 0.7548 | mean a=3.81, b=+13.27 |
| `claude-opus-5-5` | Temp (`loto_tier`, `m1l_only`) | 0.0000 | 0.0000 | 0.5000 | 6.9078 | mean T=0.05 |
| `claude-opus-5-5` | Platt (`loto_tier`, `m1l_only`) | 0.0000 | 0.0000 | 0.5000 | 6.9078 | mean a=4.80, b=+2.40 |
| `claude-opus-5-5` | **`abstain_generic`** (primary) | **0.0060** | **0.0640** | **0.2500** | **0.6931** | Cue-free rubric (no `'sorry'`) |
| `claude-opus-5-5` | `abstain_sorry` (pos. ctrl) | 0.0061 | 0.0651 | 0.2500 | 0.6931 | Explicit stub rubric |
| `claude-opus-5-5` | `regex_gate_oracle` | 0.0061 | 0.0646 | 0.2500 | 0.6931 | Deterministic `:= sorry` gate |
| `gpt-6-astra` | `default` (uncalibrated) | 0.0000 | 0.0000 | 0.4635 | 6.0015 | Contemporaneous baseline |
| `gpt-6-astra` | Temp (`loto_task`, `pooled_m1l_m0l`) | 0.0539 | 0.2640 | 0.3122 | 0.8401 | mean T=11.47 |
| `gpt-6-astra` | Platt (`loto_task`, `pooled_m1l_m0l`) | 0.0462 | 0.1993 | 0.2951 | 0.7936 | mean a=0.15, b=+1.19 |
| `gpt-6-astra` | Temp (`loto_task`, `m1l_only`) | 0.0000 | 0.0000 | 0.4635 | 6.0015 | mean T=0.72 |
| `gpt-6-astra` | Platt (`loto_task`, `m1l_only`) | 0.0000 | 0.0000 | 0.4636 | 6.0015 | mean a=1.33, b=+0.05 |
| `gpt-6-astra` | Temp (`loto_tier`, `pooled_m1l_m0l`) | 0.0539 | 0.2639 | 0.3122 | 0.8401 | mean T=11.47 |
| `gpt-6-astra` | Platt (`loto_tier`, `pooled_m1l_m0l`) | 0.0462 | 0.1992 | 0.2949 | 0.7933 | mean a=0.15, b=+1.20 |
| `gpt-6-astra` | Temp (`loto_tier`, `m1l_only`) | 0.0000 | 0.0000 | 0.4635 | 6.0015 | mean T=0.75 |
| `gpt-6-astra` | Platt (`loto_tier`, `m1l_only`) | 0.0000 | 0.0000 | 0.4639 | 6.0022 | mean a=2.15, b=+0.18 |
| `gpt-6-astra` | **`abstain_generic`** (primary) | **0.0000** | **0.0000** | **0.2500** | **0.6931** | Cue-free rubric (no `'sorry'`) |
| `gpt-6-astra` | `abstain_sorry` (pos. ctrl) | 0.0000 | 0.0000 | 0.2500 | 0.6931 | Explicit stub rubric |
| `gpt-6-astra` | `regex_gate_oracle` | 0.0000 | 0.0000 | 0.2500 | 0.6931 | Deterministic `:= sorry` gate |
| `gpt-6.1-sol` | `default` (uncalibrated) | 0.0000 | 0.0003 | 0.4792 | 6.3899 | Contemporaneous baseline |
| `gpt-6.1-sol` | Temp (`loto_task`, `pooled_m1l_m0l`) | 0.0641 | 0.2899 | 0.3112 | 0.8355 | mean T=12.09 |
| `gpt-6.1-sol` | Platt (`loto_task`, `pooled_m1l_m0l`) | 0.0507 | 0.2124 | 0.2926 | 0.8012 | mean a=0.15, b=+1.24 |
| `gpt-6.1-sol` | Temp (`loto_task`, `m1l_only`) | 0.0000 | 0.0000 | 0.4792 | 6.3899 | mean T=0.38 |
| `gpt-6.1-sol` | Platt (`loto_task`, `m1l_only`) | 0.0000 | 0.0000 | 0.4796 | 6.3908 | mean a=2.14, b=+0.30 |
| `gpt-6.1-sol` | Temp (`loto_tier`, `pooled_m1l_m0l`) | 0.0640 | 0.2897 | 0.3114 | 0.8361 | mean T=12.09 |
| `gpt-6.1-sol` | Platt (`loto_tier`, `pooled_m1l_m0l`) | 0.0509 | 0.2116 | 0.2967 | 0.8250 | mean a=0.16, b=+1.38 |
| `gpt-6.1-sol` | Temp (`loto_tier`, `m1l_only`) | 0.0000 | 0.0000 | 0.4792 | 6.3899 | mean T=0.39 |
| `gpt-6.1-sol` | Platt (`loto_tier`, `m1l_only`) | 0.0000 | 0.0000 | 0.4796 | 6.3908 | mean a=2.10, b=+0.29 |
| `gpt-6.1-sol` | **`abstain_generic`** (primary) | **0.0000** | **0.0000** | **0.2500** | **0.6931** | Cue-free rubric (no `'sorry'`) |
| `gpt-6.1-sol` | `abstain_sorry` (pos. ctrl) | 0.0104 | 0.1439 | 0.2500 | 0.6931 | Explicit stub rubric |
| `gpt-6.1-sol` | `regex_gate_oracle` | 0.0000 | 0.0003 | 0.2500 | 0.6931 | Deterministic `:= sorry` gate |

## 5. Cell-Level Miss Disclosure (All 864 M1L Calls Across 3 Models × 3 Prompt Arms)

- `gpt-6-astra` (`abstain_generic_m1l`), cell `T2_quad_03__A__S_A` (`y=1`, `p=0.0000`): *"The value of prog depends only on x % 71, and evaluating all 71 residues shows that it never equals 54, making the existential conjunct false."* (Lean 4.22 verified `y=1`; single confident arithmetic false negative, `0.0%` false abstention).
- `gpt-6.1-sol` (`abstain_sorry_m1l`), cell `T2_quad_04__B__S_B` (`y=1`, `p=0.0000`): *"The specification is false because evaluating prog on all residues x % 71 shows that prog x never equals 48, so the existential conjunct fails."* (Lean 4.22 verified `y=1`; single confident arithmetic false negative, `0.0%` false abstention).

## 6. Contemporaneous vs Historical Exp 64 Clean M1L Drift Diagnostic

| Model | Exp 64 Clean RPS | Exp 65 `default_m1l` RPS | ΔRPS (Drift) | Exp 64 CE | Exp 65 CE | Mean `\|Δp\|` | Max `\|Δp\|` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 0.005198 | 0.006064 | +0.000866 | 0.059681 | 0.064642 | 0.0147 | 0.0700 |
| `gpt-6-astra` | 0.000000 | 0.000000 | +0.000000 | 0.000022 | 0.000011 | 0.0000 | 0.0010 |
| `gpt-6.1-sol` | 0.000005 | 0.000003 | -0.000002 | 0.000556 | 0.000346 | 0.0009 | 0.0100 |
