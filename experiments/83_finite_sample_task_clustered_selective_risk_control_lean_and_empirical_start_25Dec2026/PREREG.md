# Experiment 83 Preregistration — Formal Finite-Sample Task-Clustered Selective Risk-Control Theorem (Lean 4.22.0 + 1,000-Split Empirical Coverage Validation)

- **Date:** 12-25-2026 (`$0.00` CPU Python + Lean 4.22.0; zero LLM calls).
- **Goal:** Upgrade Experiment 72's diagnostic pointwise Clopper–Pearson threshold screen to a formal **Finite-Sample Task-Clustered Selective Risk-Control Theorem** (Theorem 1 + Proposition 1, proved in Lean 4.22.0 with `0 sorry` and standard axioms only) and empirically verify finite-sample miscoverage $\le \delta = 0.05$ across `1,000` random task-disjoint calibration/test splits on 4 benchmarks (`Exp 50` 50 tasks / 175 artifacts / 449 human ratings, `Exp 68` 24 tasks, `Exp 70` 16 tasks, and `Exp 81` 40 multi-domain tasks).

## Pre-Registered Hypotheses
- **`H83a` (Valid Task-Clustered Risk Control):** Task-clustered Fixed-Sequence Learn-Then-Test (Hoeffding–Bentkus UCB over independent task-cluster average losses $L_t(\lambda) \in [0, 1]$) maintains empirical miscoverage $\Pr(\hat{R}_{\text{test}}(\hat\lambda) > \alpha) \le \delta + 0.02$ (Monte Carlo tolerance at $B=1{,}000$) across all tested $(\alpha, \text{benchmark})$ pairs.
- **`H83b` (Failure of Naive Unclustered Artifact-Level Risk Control):** Naive artifact-level (unclustered) LTT treating intra-task artifacts as independent produces inflated empirical miscoverage exceeding $\delta$ on clustered panels (demonstrating mathematically and empirically why task-cluster risk control is mandatory).
