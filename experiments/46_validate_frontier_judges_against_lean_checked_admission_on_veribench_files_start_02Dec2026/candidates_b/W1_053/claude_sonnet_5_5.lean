import Mathlib

/-- Precondition: nonnegative ticks and high not below low. -/
def Pre (high low prevClose : Int) : Prop :=
  0 ≤ high ∧ 0 ≤ low ∧ 0 ≤ prevClose ∧ low ≤ high

instance (h l c : Int) : Decidable (Pre h l c) := by
  unfold Pre; infer_instance

/-- Absolute difference of two integers. -/
def absDiff (a b : Int) : Int := if a ≥ b then a - b else b - a

/-- Implementation; `none` models the AssertionError raised when the precondition fails. -/
def trueRange (high low prevClose : Int) : Option Int :=
  if Pre high low prevClose then
    some (max (max (high - low) (absDiff high prevClose)) (absDiff low prevClose))
  else none

/-- Postcondition: `r` is the maximum of the three candidate ranges. -/
def Post (high low prevClose r : Int) : Prop :=
  high - low ≤ r ∧ |high - prevClose| ≤ r ∧ |low - prevClose| ≤ r ∧
  (r = high - low ∨ r = |high - prevClose| ∨ r = |low - prevClose|)

theorem absDiff_eq (a b : Int) : absDiff a b = |a - b| := by
  unfold absDiff
  split_ifs with h
  · rw [abs_of_nonneg (by omega)]
  · rw [abs_of_neg (by omega)]
    omega

theorem trueRange_correct (h l c : Int) (hp : Pre h l c) :
    ∃ r, trueRange h l c = some r ∧ Post h l c r := by
  refine ⟨max (max (h - l) (absDiff h c)) (absDiff l c), ?_, ?_⟩
  · unfold trueRange
    rw [if_pos hp]
  · simp only [Post, absDiff_eq, abs_eq_max_neg]
    omega

theorem trueRange_rejects (h l c : Int) (hp : ¬ Pre h l c) :
    trueRange h l c = none := by
  unfold trueRange
  rw [if_neg hp]

theorem Post_unique (h l c r₁ r₂ : Int) (h1 : Post h l c r₁) (h2 : Post h l c r₂) :
    r₁ = r₂ := by
  simp only [Post, abs_eq_max_neg] at h1 h2
  omega

theorem trueRange_nonneg (h l c r : Int) (hp : Pre h l c)
    (hr : trueRange h l c = some r) : 0 ≤ r := by
  unfold trueRange at hr
  rw [if_pos hp] at hr
  cases hr
  unfold Pre at hp
  simp only [absDiff_eq, abs_eq_max_neg]
  omega
