import Mathlib

/-- Faithful implementation: returns `some len2` if `len1 ≤ buf_size`, else `none`. -/
def unsafeDoubleRead (len1 len2 buf_size : Int) : Option Int :=
  if len1 ≤ buf_size then some len2 else none

/-- The Python `check` function on fixed examples. -/
def checkExamples (candidate : Int → Int → Int → Option Int) : Bool :=
  decide (candidate 5 5 100 = some 5) &&
  decide (candidate 5 999 100 = some 999) &&
  decide (candidate 200 200 100 = none) &&
  decide (candidate 100 100 100 = some 100) &&
  decide (candidate 50 0 100 = some 0)

/-- No precondition: any integers are accepted. -/
def Pre (_len1 _len2 _buf_size : Int) : Prop := True

/-- Postcondition: relates the output to the inputs. -/
def Post (len1 len2 buf_size : Int) (r : Option Int) : Prop :=
  (len1 ≤ buf_size → r = some len2) ∧ (¬ len1 ≤ buf_size → r = none)

theorem unsafeDoubleRead_correct (len1 len2 buf_size : Int)
    (h : Pre len1 len2 buf_size) :
    Post len1 len2 buf_size (unsafeDoubleRead len1 len2 buf_size) := by
  unfold Post unsafeDoubleRead
  constructor
  · intro h1; simp [h1]
  · intro h1; simp [h1]

theorem unsafeDoubleRead_examples : checkExamples unsafeDoubleRead = true := by
  decide

theorem unsafeDoubleRead_isSome_iff (len1 len2 buf_size : Int) :
    (unsafeDoubleRead len1 len2 buf_size).isSome = true ↔ len1 ≤ buf_size := by
  unfold unsafeDoubleRead
  by_cases h : len1 ≤ buf_size <;> simp [h]

theorem unsafeDoubleRead_unvalidated (len1 len2 buf_size : Int) (h : len1 ≤ buf_size) :
    unsafeDoubleRead len1 len2 buf_size = some len2 := by
  simp [unsafeDoubleRead, h]
