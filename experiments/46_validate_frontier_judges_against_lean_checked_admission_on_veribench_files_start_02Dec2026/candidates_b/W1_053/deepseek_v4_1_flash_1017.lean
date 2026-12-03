import Mathlib

namespace TALibTRange

/-- Boolean version of the Python `pre_condition`. -/
def pre_condition (high low prev_close : Int) : Bool :=
  decide (high ≥ 0) && decide (low ≥ 0) && decide (prev_close ≥ 0) && decide (high ≥ low)

/-- Logical precondition corresponding to the Python assertion. -/
def Pre (high low prev_close : Int) : Prop :=
  high ≥ 0 ∧ low ≥ 0 ∧ prev_close ≥ 0 ∧ high ≥ low

/-- Absolute difference of two integers. -/
def absDiff (a b : Int) : Int :=
  if a ≥ b then a - b else b - a

/-- TA-Lib true range over integer price ticks. -/
def my_talib_true_range (high low prev_close : Int) : Int :=
  max (high - low) (max (absDiff high prev_close) (absDiff low prev_close))

/-- Postcondition for the true-range computation. -/
def Post (high low prev_close result : Int) : Prop :=
  result = max (high - low) (max (absDiff high prev_close) (absDiff low prev_close)) ∧
  0 ≤ result

/-- The Python `check` harness, represented as a Boolean test. -/
def check (candidate : Int → Int → Int → Int) : Bool :=
  (candidate 110 100 105 == 10) &&
  (candidate 110 100 120 == 20) &&
  (candidate 110 100 90 == 20) &&
  (candidate 100 100 100 == 0) &&
  (candidate 101 100 100 == 1)

theorem absDiff_nonneg (a b : Int) : 0 ≤ absDiff a b := by
  unfold absDiff
  split_ifs with h
  · omega
  · have hlt : a < b := lt_of_not_ge h
    omega

/-- Main correctness theorem: under the precondition, the implementation satisfies the
    specified true-range postcondition. -/
theorem my_talib_true_range_correct (high low prev_close : Int)
    (hPre : Pre high low prev_close) :
    Post high low prev_close (my_talib_true_range high low prev_close) := by
  unfold Post my_talib_true_range
  constructor
  · rfl
  · have h1 : 0 ≤ high - low := by
      have hle : low ≤ high := hPre.2.2.2
      omega
    exact le_trans h1
      (le_max_left (high - low) (max (absDiff high prev_close) (absDiff low prev_close)))

/-- The implementation passes the fixed examples from the Python `check` function. -/
theorem my_talib_true_range_passes_check :
    check my_talib_true_range = true := by
  decide

end TALibTRange
