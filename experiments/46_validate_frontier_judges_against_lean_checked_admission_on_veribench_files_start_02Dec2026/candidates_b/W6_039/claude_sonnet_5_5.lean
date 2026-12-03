import Mathlib

def unsafeDivide (n d : Int) : Int :=
  if d = 0 then 0 else Int.fdiv n d

def Pre (n d : Int) : Prop := True

def Post (n d r : Int) : Prop :=
  (d = 0 → r = 0) ∧ (d ≠ 0 → r = Int.fdiv n d)

theorem unsafeDivide_correct (n d : Int) (h : Pre n d) :
    Post n d (unsafeDivide n d) := by
  unfold Post unsafeDivide
  constructor
  · intro hd
    simp [hd]
  · intro hd
    simp [hd]

theorem unsafeDivide_zero (n : Int) : unsafeDivide n 0 = 0 := by
  simp [unsafeDivide]

theorem unsafeDivide_zero_ambiguous :
    unsafeDivide 5 0 = unsafeDivide 0 1 := by
  decide

theorem unsafeDivide_example1 : unsafeDivide 10 2 = 5 := by decide
theorem unsafeDivide_example2 : unsafeDivide 9 3 = 3 := by decide
theorem unsafeDivide_example3 : unsafeDivide 5 0 = 0 := by decide
theorem unsafeDivide_example4 : unsafeDivide 100 0 = 0 := by decide
theorem unsafeDivide_example5 : unsafeDivide 0 1 = 0 := by decide
theorem unsafeDivide_floor_neg : unsafeDivide (-7) 2 = -4 := by decide
