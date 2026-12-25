# Experiment 83 Results — Task-Clustered vs. Naive Artifact-Level Selective Risk Control (Lean 4.22.0 Lemmas + 1,000-Trial Validation)

- **Date:** 12-25-2026 | **Spend:** `$0.00` (CPU Python + Lean 4.22.0; zero LLM calls).
- **Lean 4.22.0 Formal Lemmas (`lean/ClusteredRiskControl.lean`):** `5/5` deterministic algebraic/combinatorial theorems kernel-verified with `0 sorry`, `0 Lean.ofReduceBool`, standard/empty axioms only (`channel1_zero_false_alarms`, `channel2_reffree_zero_false_alarms`, `dual_channel_zero_false_alarms` [0 axioms]; `cluster_sum_bounded`, `fixed_sequence_first_unsafe` [`{propext, Quot.sound}`]), paired analytically with the published Hoeffding–Bentkus UCB (Bates et al., 2021; Angelopoulos et al., 2025).
- **Distinction (per Codex QA `AMENDMENT_01`):** `HighICC_Clustered_100x6_Pop` evaluates **exact population miscoverage** `Pr(R_pop(hat_lam) > alpha)` over `1,000` fresh i.i.d. `100`-task calibration draws against a `20,000`-task population; real finite panels (`Exp50_Human449_Astra`, `Exp79_VB256_M1equiv_Opus`) report **50/50 held-out split exceedance** `Pr(R_test(hat_lam) > alpha)` alongside selection rate and both unconditional (0 on non-selected splits) and conditional acceptance.

| Benchmark | Metric | Tasks / Arts | `α` | Clustered Rate (`≤0.05`) | Clust. Select / Uncond. Acc (Cond.) | Naive Art. Rate | Naive Select / Uncond. Acc (Cond.) |
|---|---|---:|---:|---:|---:|---:|---:|
| `Exp50_Human449_Astra` | Heldout Exc. | 50 / 175 | 0.05 | **0.0000** | 0.000 / 0.000 (0.000) | 0.1200 | 0.120 / 0.071 (0.595) |
| `Exp50_Human449_Astra` | Heldout Exc. | 50 / 175 | 0.10 | **0.0000** | 0.000 / 0.000 (0.000) | 0.1140 | 0.307 / 0.186 (0.607) |
| `Exp50_Human449_Astra` | Heldout Exc. | 50 / 175 | 0.15 | **0.0150** | 0.122 / 0.074 (0.607) | 0.2190 | 0.843 / 0.544 (0.646) |
| `Exp79_VB256_M1equiv_Opus` | Heldout Exc. | 24 / 72 | 0.05 | **0.0000** | 0.000 / 0.000 (0.000) | 0.0000 | 0.000 / 0.000 (0.000) |
| `Exp79_VB256_M1equiv_Opus` | Heldout Exc. | 24 / 72 | 0.10 | **0.0000** | 0.000 / 0.000 (0.000) | 0.0000 | 1.000 / 0.285 (0.285) |
| `Exp79_VB256_M1equiv_Opus` | Heldout Exc. | 24 / 72 | 0.15 | **0.0000** | 0.000 / 0.000 (0.000) | 0.0000 | 1.000 / 0.316 (0.316) |
| `HighICC_Clustered_100x6_Pop` | Pop. Miscov. | 100 / 600 | 0.05 | **0.0000** | 0.812 / 0.187 (0.230) | 0.1040 | 1.000 / 0.420 (0.420) |
| `HighICC_Clustered_100x6_Pop` | Pop. Miscov. | 100 / 600 | 0.10 | **0.0010** | 1.000 / 0.451 (0.451) | 0.0620 | 1.000 / 0.656 (0.656) |
| `HighICC_Clustered_100x6_Pop` | Pop. Miscov. | 100 / 600 | 0.15 | **0.0020** | 1.000 / 0.642 (0.642) | 0.1420 | 1.000 / 0.815 (0.815) |
