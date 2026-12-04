# Defense backup slide — "High r does not mean unbiased" (Exp 52)

**TLDR:** one slide, figure `experiments/52_correlation_is_blind_to_offset_and_scale_external_judge_benchmarks_start_03Dec2026/results/fig_corr_blind_to_offset.pdf`.

**Title:** Correlation is blind to a judge's offset and scale — proven, and seen on external benchmarks

- **Theorem (Lean 4 + Mathlib, no sorry):** r(human, a + b·judge) = r(human, judge) for every a and b > 0; the judge "human + c" has r = 1 but bias c, MSE c², CCC < 1.
- **SummEval, G-Eval GPT-4:** r ≈ 0.58–0.61, judge under-grades by 0.72–1.01 pts (1–5), CCC 0.37–0.42.
- **HANNA, ChatGPT:** coherence r = 0.56, bias −1.68 pts, CCC 0.19 (ICC(C,1) 0.55 vs ICC(A,1) 0.19).
- **BiGGen-Bench, GPT-4-Turbo:** r = 0.63, bias −0.05, CCC 0.62 — same r, level-calibrated.
- **Ours (Exp 22 FSC judge):** r = 0.86, +0.91 pts over-grading; TMLR audit −0.825 pts with ICC(A,1).
- **Takeaway:** report bias with CI + CCC/ICC(A,1) + Bland–Altman next to r; r alone cannot distinguish a calibrated judge from a shifted one.

Speaker note: "Mean subtraction removes the offset, dividing by the standard deviation removes the scale — so correlation literally cannot see systematic over- or under-grading. We proved it in Lean and it shows up on two of three public judge benchmarks."
