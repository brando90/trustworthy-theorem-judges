/-
TLDR: Machine-checked (Lean 4 + Mathlib, no `sorry`) version of the "obvious" fact behind
Exp 52: the sample Pearson correlation is invariant under any affine map x ↦ a + b·x with
b > 0 (in either argument) and flips sign for b < 0, while mean bias, MSE and Lin's
concordance correlation coefficient (CCC) do change. So a judge can have r = 1 with the
humans and still be off by any constant.
-/
import Mathlib

open Finset

namespace CorrInvariance

variable {ι : Type*} [Fintype ι]

/-- Sample mean over a finite, nonempty index set of items. -/
noncomputable def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / (Fintype.card ι)

/-- Unnormalized sample covariance (the `1/n` factors cancel inside `pearson`). -/
noncomputable def cov (x y : ι → ℝ) : ℝ := ∑ i, (x i - mean x) * (y i - mean y)

/-- Sample Pearson correlation. -/
noncomputable def pearson (x y : ι → ℝ) : ℝ := cov x y / Real.sqrt (cov x x * cov y y)

/-- Mean bias of judge `j` against human `h` (judge minus human). -/
noncomputable def meanBias (h j : ι → ℝ) : ℝ := mean (fun i => j i - h i)

/-- Mean squared error of judge `j` against human `h`. -/
noncomputable def mse (h j : ι → ℝ) : ℝ := mean (fun i => (j i - h i) ^ 2)

/-- Lin's concordance correlation coefficient, written with unnormalized sums:
`2 Sxy / (Sxx + Syy + n (x̄ - ȳ)²)`. -/
noncomputable def ccc (x y : ι → ℝ) : ℝ :=
  2 * cov x y / (cov x x + cov y y + (Fintype.card ι) * (mean x - mean y) ^ 2)

/-- The affine map `x ↦ a + b x` applied to every item. -/
def affine (a b : ℝ) (x : ι → ℝ) : ι → ℝ := fun i => a + b * x i

variable [Nonempty ι]

lemma card_ne_zero_real : (Fintype.card ι : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)

lemma mean_affine (a b : ℝ) (x : ι → ℝ) : mean (affine a b x) = a + b * mean x := by
  have hn := card_ne_zero_real (ι := ι)
  unfold mean affine
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp
  ring

lemma dev_affine (a b : ℝ) (x : ι → ℝ) (i : ι) :
    affine a b x i - mean (affine a b x) = b * (x i - mean x) := by
  rw [mean_affine]; unfold affine; ring

lemma cov_affine_left (a b : ℝ) (x y : ι → ℝ) :
    cov (affine a b x) y = b * cov x y := by
  unfold cov
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dev_affine]; ring

lemma cov_affine_right (a b : ℝ) (x y : ι → ℝ) :
    cov x (affine a b y) = b * cov x y := by
  unfold cov
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dev_affine]; ring

lemma cov_affine_self (a b : ℝ) (x : ι → ℝ) :
    cov (affine a b x) (affine a b x) = b ^ 2 * cov x x := by
  rw [cov_affine_left, cov_affine_right]; ring

omit [Nonempty ι] in
lemma cov_self_nonneg (x : ι → ℝ) : 0 ≤ cov x x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

/-- **Main theorem (left).** Pearson r is unchanged when the first variable is mapped
by `a + b·x` with `b > 0`. -/
theorem pearson_affine_left_pos (a b : ℝ) (hb : 0 < b) (x y : ι → ℝ) :
    pearson (affine a b x) y = pearson x y := by
  unfold pearson
  rw [cov_affine_left, cov_affine_self, mul_assoc,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le,
    mul_div_mul_left _ _ hb.ne']

/-- **Main theorem (right).** Pearson r is unchanged when the second variable (the judge)
is mapped by `a + b·y` with `b > 0`: any shift and any positive rescaling of the judge. -/
theorem pearson_affine_right_pos (a b : ℝ) (hb : 0 < b) (x y : ι → ℝ) :
    pearson x (affine a b y) = pearson x y := by
  unfold pearson
  rw [cov_affine_right, cov_affine_self,
    show cov x x * (b ^ 2 * cov y y) = b ^ 2 * (cov x x * cov y y) by ring,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le,
    mul_div_mul_left _ _ hb.ne']

/-- Pearson r flips sign when the first variable is mapped with `b < 0`. -/
theorem pearson_affine_left_neg (a b : ℝ) (hb : b < 0) (x y : ι → ℝ) :
    pearson (affine a b x) y = - pearson x y := by
  unfold pearson
  rw [cov_affine_left, cov_affine_self, mul_assoc,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs, abs_of_neg hb]
  have hb' : b ≠ 0 := hb.ne
  rw [neg_mul, div_neg, mul_div_mul_left _ _ hb']

/-- Pearson r flips sign when the second variable is mapped with `b < 0`. -/
theorem pearson_affine_right_neg (a b : ℝ) (hb : b < 0) (x y : ι → ℝ) :
    pearson x (affine a b y) = - pearson x y := by
  unfold pearson
  rw [cov_affine_right, cov_affine_self,
    show cov x x * (b ^ 2 * cov y y) = b ^ 2 * (cov x x * cov y y) by ring,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs, abs_of_neg hb]
  have hb' : b ≠ 0 := hb.ne
  rw [neg_mul, div_neg, mul_div_mul_left _ _ hb']

omit [Nonempty ι] in
/-- A non-constant variable has correlation 1 with itself. -/
theorem pearson_self (x : ι → ℝ) (hx : 0 < cov x x) : pearson x x = 1 := by
  unfold pearson
  rw [Real.sqrt_mul_self hx.le, div_self hx.ne']

/-- Mean bias moves one-for-one with a shift of the judge: it is *not* shift-invariant. -/
theorem meanBias_shift (h j : ι → ℝ) (c : ℝ) :
    meanBias h (affine c 1 j) = c + meanBias h j := by
  unfold meanBias
  have : (fun i => affine c 1 j i - h i) = affine c 1 (fun i => j i - h i) := by
    funext i; unfold affine; ring
  rw [this, mean_affine, one_mul]

lemma mean_const (c : ℝ) : mean (fun _ : ι => c) = c := by
  have hn := card_ne_zero_real (ι := ι)
  unfold mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- A judge equal to the human score plus a constant `c` has MSE `c²`. -/
theorem mse_shift_self (h : ι → ℝ) (c : ℝ) : mse h (affine c 1 h) = c ^ 2 := by
  unfold mse
  have : (fun i => (affine c 1 h i - h i) ^ 2) = fun _ => c ^ 2 := by
    funext i; unfold affine; ring
  rw [this, mean_const]

/-- Lin's CCC of a human score with "human + c" is `2Sxx / (2Sxx + n c²)`. -/
theorem ccc_shift_self (h : ι → ℝ) (c : ℝ) :
    ccc h (affine c 1 h) =
      2 * cov h h / (2 * cov h h + (Fintype.card ι) * c ^ 2) := by
  unfold ccc
  rw [cov_affine_right, cov_affine_self, mean_affine]
  congr 1 <;> ring

/-- ... which is strictly below 1 whenever the shift is non-zero. -/
theorem ccc_shift_self_lt_one (h : ι → ℝ) (hh : 0 < cov h h) (c : ℝ) (hc : c ≠ 0) :
    ccc h (affine c 1 h) < 1 := by
  rw [ccc_shift_self]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hc2 : 0 < (Fintype.card ι : ℝ) * c ^ 2 := mul_pos hn (pow_pos (abs_pos.mpr hc) 2 |>.trans_eq (sq_abs c))
  rw [div_lt_one (by linarith)]
  linarith

/-- **Headline corollary (the Exp 22 situation, in general).** For any non-constant human
score vector `h` and any non-zero offset `c`, the judge `h + c` has Pearson r = 1 with the
humans, yet its mean bias is `c`, its MSE is `c²` and its CCC is strictly below 1. -/
theorem perfect_correlation_with_any_bias (h : ι → ℝ) (hh : 0 < cov h h) (c : ℝ)
    (hc : c ≠ 0) :
    pearson h (affine c 1 h) = 1 ∧ meanBias h (affine c 1 h) = c ∧
      mse h (affine c 1 h) = c ^ 2 ∧ ccc h (affine c 1 h) < 1 := by
  refine ⟨?_, ?_, mse_shift_self h c, ccc_shift_self_lt_one h hh c hc⟩
  · rw [pearson_affine_right_pos c 1 one_pos, pearson_self h hh]
  · rw [meanBias_shift]
    have : meanBias h h = 0 := by
      unfold meanBias
      simp only [sub_self]
      exact mean_const 0
    rw [this, add_zero]

/-- Concrete witness on two items: humans (0, 1), judge (1, 2) = humans + 1. -/
theorem concrete_counterexample :
    pearson (ι := Fin 2) ![0, 1] (affine 1 1 ![0, 1]) = 1 ∧
      meanBias (ι := Fin 2) ![0, 1] (affine 1 1 ![0, 1]) = 1 ∧
      mse (ι := Fin 2) ![0, 1] (affine 1 1 ![0, 1]) = 1 := by
  have hcov : 0 < cov (ι := Fin 2) ![0, 1] ![0, 1] := by
    simp [cov, mean, Fin.sum_univ_two]
    norm_num
  obtain ⟨h1, h2, h3, _⟩ := perfect_correlation_with_any_bias _ hcov 1 one_ne_zero
  exact ⟨h1, h2, by rw [h3]; norm_num⟩

end CorrInvariance
