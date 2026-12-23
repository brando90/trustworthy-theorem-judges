# Experiment 72 — Pre-Registration: Decision-Theoretic Proper-Score Decomposition, Risk-Controlled Selective Triage, and Bootstrap Robustness

- **Date:** 12-23-2026 (America/Chicago)
- **Directory:** `experiments/72_sanmi_decision_theoretic_decomposition_and_risk_controlled_triage_start_23Dec2026/`
- **Spend & Compute:** `$0.00` (100% deterministic CPU Python over committed frozen receipts of Experiments 50, 68, and—once landed—Experiments 70 and 71).

## 1. Scientific Motivation (Addressing Statistical-ML / Sanmi Koyejo Critiques)
Beyond headline RPS, CE, TVD, and Spearman numbers, a rigorous statistical-ML evaluation of formal-specification judges requires answering four decision-theoretic questions:
1. **Miscalibration vs. Discrimination (`RPS = UNC - DSC + MCB`):** Using exact threshold-wise Isotonic PAV decomposition (Gneiting & Resin 2023), how much of each judge's RPS loss on the 449 real expert ratings (Exp 50) and on hard + stubbed Lean tasks (Exp 68, plus Exps 70 & 71) is fixable miscalibration (`MCB`) versus irreducible lack of discrimination (`DSC`)?
2. **Asymmetric Safety-Critical Cost ($c_{\text{FN}}/c_{\text{FP}} \in \{1, 2, 5, 10\}$):** Under Bayes-optimal thresholding ($\tau^* = c_{\text{FN}} / (c_{\text{FN}} + c_{\text{FP}})$), how does miscalibration distort safety-critical expected cost when false-accepting a bad specification costs $5\times$–$10\times$ a false alarm?
3. **Finite-Sample Clopper–Pearson Risk-Controlled Selective Triage ($\alpha \in \{0.05, 0.10\}$):** Under strict leave-one-task-out (LOTO) threshold selection enforcing exact finite-sample Clopper–Pearson upper confidence bound $\le \alpha$ on false-accept rate, what safe auto-accept coverage do `default`, `LOTO fitted Platt/Temp`, and `abstain_generic` achieve?
4. **Irreducible Human Noise Floor & Bootstrap Method Sensitivity:** What is the leave-one-rating-out human RPS ceiling on Exp 50's 449 expert ratings, and do headline paired-RPS intervals remain invariant across task-cluster percentile, BCa, and Bayesian Dirichlet (`Dir(1,...,1)`) bootstraps (`B = 10,000`, `seed = 2026122372`)?

## 2. Outputs & Verification
- Deterministic JSON receipt: `results/summary72.json` (`allow_nan=False`, exact identity check `|RPS - (UNC - DSC + MCB)| < 1e-10`).
- Report: `results.md` + two publication-ready vector PDF figures in `paper_latex/ICML_2027_Trustworthy_Judges/figures/` (`fig_exp72_murphy_mcb_dsc.pdf`, `fig_exp72_risk_controlled_triage.pdf`).
- Audited by 1-pass Codex Light QA (`gpt-6-astra` `high`).
