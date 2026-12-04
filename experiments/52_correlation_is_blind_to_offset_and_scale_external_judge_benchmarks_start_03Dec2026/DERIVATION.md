# Why correlation cannot see a judge's offset or scale

**TLDR:** Pearson r is unchanged when the judge's scores are replaced by a + b·(judge) for any a and any b > 0 (and flips sign for b < 0); Spearman ρ is unchanged under any strictly increasing map. Mean bias, MSE, ICC(A,1) and Lin's CCC do change. So "r is high" says nothing about whether the judge over- or under-grades. The finite-sample statement is machine-checked in [`lean/CorrInvariance.lean`](lean/CorrInvariance.lean) (Lean 4 + Mathlib, no `sorry`) and checked numerically in [`scripts/simulate.py`](scripts/simulate.py).

## Setup

Items i = 1..n. Human scores h_i, judge scores j_i. Means h̄, j̄. Unnormalized (co)variances
S_hj = Σ (h_i − h̄)(j_i − j̄), S_hh = Σ (h_i − h̄)², S_jj = Σ (j_i − j̄)².

r(h, j) = S_hj / √(S_hh · S_jj).

## 1. Pearson is invariant to the judge's offset and positive scale

Let j'_i = a + b·j_i.

1. Mean: j̄' = a + b·j̄ (linearity of the sum).
2. Deviations: j'_i − j̄' = b·(j_i − j̄). **Subtracting the mean removes a** (the offset).
3. So S_hj' = b·S_hj and S_j'j' = b²·S_jj.
4. r(h, j') = b·S_hj / √(S_hh · b² · S_jj) = (b/|b|)·r(h, j). **Dividing by the standard deviation removes |b|** (the scale).

Hence r(h, a + b·j) = r(h, j) for b > 0 and = −r(h, j) for b < 0. The same holds in the first argument. (Lean: `pearson_affine_right_pos`, `pearson_affine_left_pos`, `pearson_affine_right_neg`, `pearson_affine_left_neg`.)

## 2. Spearman is invariant to any strictly increasing distortion

ρ is Pearson on ranks. A strictly increasing g keeps the order of the j_i, so rank(g(j_i)) = rank(j_i) for every i (ties stay ties), and ρ(h, g(j)) = ρ(h, j). This covers offsets, positive scaling, and any nonlinear "compress the top / stretch the bottom" judge. (Numerical check in `simulate.py`; not formalized.)

## 3. Absolute-agreement metrics are not invariant

- **Mean bias** b̂ = mean(j − h). A shift by c gives b̂ + c (Lean: `meanBias_shift`). Scaling the judge around the human mean, j' = h̄ + b(j − h̄), multiplies it: bias' = b·b̂.
- **MSE** = mean((j − h)²) = b̂² + variance of (j − h). The judge h + c has MSE c² while r = 1 (Lean: `mse_shift_self`, `perfect_correlation_with_any_bias`).
- **Lin's CCC** = 2 S_hj / (S_hh + S_jj + n (h̄ − j̄)²) = r · C_b, where C_b ≤ 1 is a bias-correction factor that drops with location shift (h̄ − j̄) and with scale mismatch (S_jj ≠ S_hh). For j = h + c: CCC = 2 S_hh / (2 S_hh + n c²) < 1 for c ≠ 0 (Lean: `ccc_shift_self`, `ccc_shift_self_lt_one`).
- **ICC(A,1)** (two-way, absolute agreement, single rater) includes the between-rater (column) mean square in its denominator, so a constant offset between human and judge lowers it; ICC(C,1) (consistency) would not. With k = 2 raters ICC(A,1) ≈ CCC numerically, which the results confirm.

## 4. Consequence for judge validation

The judge h + c (perfect ranking, constant over-grade c) is indistinguishable from a perfect judge by r and ρ. It is distinguished by mean bias, MSE, CCC/ICC(A,1) and a Bland–Altman plot. So a validation report should show both: r/ρ for ranking agreement, and bias with CI plus CCC or ICC(A,1) for level agreement. A single affine recalibration (fit a, b on held-out data) can remove an offset/scale bias without changing r at all, which is why "high r, biased" is a fixable but real failure.

## References

Lin (1989) *Biometrics* 45:255 (CCC). McGraw & Wong (1996) *Psychological Methods* 1:30 (ICC forms). Bland & Altman (1986) *Lancet* 1:307.
