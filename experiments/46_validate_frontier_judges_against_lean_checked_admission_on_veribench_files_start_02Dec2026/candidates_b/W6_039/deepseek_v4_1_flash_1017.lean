import Mathlib

/-- Python's `unsafe_divide`: use floor division for nonzero divisor,
and return zero for a zero divisor. -/
def unsafeDivide (n d : Int) : Int :=
  if d = 0 then 0 else Int.fdiv n d

/-- Precondition: all integer inputs are allowed. -/
def Pre (n d : Int) : Prop :=
  True

/-- Postcondition: if the divisor is zero the result is zero; otherwise
the result is the integer floor quotient `n / d`. -/
def Post (n d r : Int) : Prop :=
  if d = 0 then r = 0 else r = Int.fdiv n d

/-- Main correctness theorem. -/
theorem unsafeDivide_correct (n d : Int) (h : Pre n d) :
    Post n d (unsafeDivide n d) := by
  unfold unsafeDivide Post
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd]

/-- The benchmark's finite check function. -/
def check (candidate : Int → Int → Int) : Bool :=
  (candidate 10 2 == 5) &&
  (candidate 9 3 == 3) &&
  (candidate 5 0 == 0) &&
  (candidate 100 0 == 0) &&
  (candidate 0 1 == 0)

/-- The implementation passes the fixed examples from the Python source. -/
theorem check_unsafeDivide : check unsafeDivide = true := by
  decide
