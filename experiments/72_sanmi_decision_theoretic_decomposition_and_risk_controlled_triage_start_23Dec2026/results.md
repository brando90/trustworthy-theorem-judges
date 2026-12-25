# Experiment 72 Results — Decision-Theoretic Proper-Score Decomposition, Diagnostic LOTO Triage Screening, and Bootstrap Robustness

- **Date:** 12-23-2026 (America/Chicago)
- **Compute & Spend:** `$0.00` (100% deterministic CPU Python over Experiment 50's preregistered inputs—Experiment 27's 11-30 ratings and Experiment 28's H4 forecasts—and Experiment 68's receipts; exact Gneiting & Resin 2023 score-difference PAV identity `RPS = UNC - DSC + MCB` verified to `< 1e-12`). Experiments 70 and 71 are not included in this run.
- **Input Provenance & Review Status:** SHA-256 hashes for every actual input are recorded under `provenance` in `results/summary72.json`. These post-run diagnostic terminology corrections are not a retroactive protocol amendment; the committed Codex QA receipt is `REJECT`. Cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`, bounded reporting fixes are applied, and no second review was run. Metadata-only corrections did not regenerate the two vector figures.

## 1. Exp 50 Real Expert Ratings (449 Ratings, 175 Artifacts, 50 Tasks): Murphy PAV Decomposition
- **Set-aware constant RPS:** `0.1186` | **Unshrunk LORO human peer RPS:** `0.0876` (separate from Exp 50's shrunk `λ = 0.1` human baseline `0.0816`; not an irreducible floor). Note: empirical-distribution `Emp-H RPS` excludes `0.0300` of within-artifact human rating variance.

| Judge | Exp 50 RPS | Rel. Gain vs Unshrunk Peer | Emp-H RPS | UNC | DSC (↑) | MCB (↓) | MCB Share |
|---|---:|---:|---:|---:|---:|---:|---:|
| `set_aware_const` | 0.1186 | 0.0% | 0.0886 | 0.1300 | 0.0468 | 0.0055 | 6.2% |
| `A_astra` | 0.1019 | 54.0% | 0.0719 | 0.1300 | 0.0900 | 0.0319 | 44.4% |
| `A_argon` | 0.0765 | 135.6% | 0.0465 | 0.1300 | 0.0970 | 0.0135 | 29.1% |
| `A_opus` | 0.0786 | 129.0% | 0.0486 | 0.1300 | 0.0937 | 0.0123 | 25.3% |
| `A_ensemble` | 0.0780 | 130.9% | 0.0480 | 0.1300 | 0.0968 | 0.0148 | 30.8% |

MCB Share is MCB divided by empirical-distribution `Emp-H RPS`, not by the rating-level Exp 50 RPS.

## 2. Exp 50 Artifact-Weighted Bootstrap Robustness (`paired ΔRPS vs set_aware_const`, `B = 10,000`)

| Judge | Mean ΔRPS (Artifact-Weighted) | Percentile 95% CI | BCa 95% CI | Bayesian Dirichlet 95% Credible Interval |
|---|---:|---:|---:|---:|
| `A_argon` | -0.0421 | [-0.0708, -0.0140] | [-0.0708, -0.0141] | [-0.0711, -0.0142] |
| `A_opus` | -0.0400 | [-0.0681, -0.0124] | [-0.0683, -0.0125] | [-0.0686, -0.0132] |
| `A_astra` | -0.0168 | [-0.0468, +0.0138] | [-0.0470, +0.0136] | [-0.0465, +0.0134] |
| `A_ensemble` | -0.0406 | [-0.0688, -0.0129] | [-0.0695, -0.0135] | [-0.0694, -0.0134] |

## 3. Exp 68 Hard + Stubbed Pooled (`M1L + M0L`): Murphy Decomposition, Asymmetric Cost (`c_FA / c_FR = 5, 10`), and Diagnostic LOTO Screening (`α = 0.10`)
- *Diagnostic note:* LOTO threshold screening uses pointwise unadjusted two-sided 95% Clopper–Pearson bounds across 101 candidate thresholds on clustered tasks (does not establish a formal finite-sample guarantee; at `n_train_pos = 46`, `0/46` has two-sided 95% UCB `0.0771 > 0.05`). Platt screening uses leak-free nested LOTO fitting.
- *Nested-Platt DSC note:* Across the three models, the absolute DSC change is at most `0.0009` (maximum `0.000868` on `gemini-4-neon-high`).

| Model | Method | RPS | DSC (↑) | MCB (↓) | Cost (`5:1`) | Cost (`10:1`) | LOTO Coverage (`α=0.10`) | Emp. FA Rate (`α=0.10`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `default_pooled` | 0.2887 | 0.0625 | 0.1012 | 0.385 | 0.422 | 0.0% (0/192) | 0.0% |
| `claude-opus-5-5` | `loto_platt_pooled` | 0.2191 | 0.0627 | 0.0319 | 0.422 | 0.500 | 0.0% (0/192) | 0.0% |
| `claude-opus-5-5` | `abstain_generic_pooled` | 0.1748 | 0.0802 | 0.0050 | 0.370 | 0.422 | 0.0% (0/192) | 0.0% |
| `gpt-6-astra` | `default_pooled` | 0.2500 | 0.0833 | 0.0833 | 0.250 | 0.250 | 25.0% (48/192) | 0.0% |
| `gpt-6-astra` | `loto_platt_pooled` | 0.1812 | 0.0833 | 0.0145 | 0.250 | 0.271 | 25.0% (48/192) | 0.0% |
| `gpt-6-astra` | `abstain_generic_pooled` | 0.1250 | 0.1250 | 0.0000 | 0.250 | 0.250 | 25.0% (48/192) | 0.0% |
| `gemini-4-neon-high` | `default_pooled` | 0.2568 | 0.0790 | 0.0859 | 0.266 | 0.266 | 24.5% (47/192) | 2.1% |
| `gemini-4-neon-high` | `loto_platt_pooled` | 0.2109 | 0.0782 | 0.0390 | 0.359 | 0.500 | 24.0% (46/192) | 2.2% |
| `gemini-4-neon-high` | `abstain_generic_pooled` | 0.1371 | 0.1146 | 0.0017 | 0.271 | 0.271 | 23.4% (45/192) | 2.2% |
