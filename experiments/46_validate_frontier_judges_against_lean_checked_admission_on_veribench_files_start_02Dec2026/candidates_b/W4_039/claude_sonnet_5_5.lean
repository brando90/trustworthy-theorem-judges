import Mathlib

/-- Faithful implementation of `safe_padding_oracle`. -/
def safePaddingOracle (paddingValid macValid : Bool) : Int :=
  if paddingValid && macValid then 0 else 1

/-- The Python `check` function's fixed examples. -/
def check (candidate : Bool → Bool → Int) : Bool :=
  candidate true true == 0 &&
  candidate true false == 1 &&
  candidate false false == 1 &&
  candidate false true == 1 &&
  candidate false false == 1

/-- Precondition: no restriction on inputs. -/
def Pre (_paddingValid _macValid : Bool) : Prop := True

/-- Postcondition: result is 0 iff both flags are true, otherwise 1. -/
def Post (paddingValid macValid : Bool) (r : Int) : Prop :=
  (paddingValid = true ∧ macValid = true → r = 0) ∧
  (¬ (paddingValid = true ∧ macValid = true) → r = 1)

theorem safePaddingOracle_correct (p m : Bool) (h : Pre p m) :
    Post p m (safePaddingOracle p m) := by
  cases p <;> cases m <;> simp [Post, safePaddingOracle]

theorem safePaddingOracle_check : check safePaddingOracle = true := by
  decide

/-- Output is always 0 or 1. -/
theorem safePaddingOracle_binary (p m : Bool) :
    safePaddingOracle p m = 0 ∨ safePaddingOracle p m = 1 := by
  cases p <;> cases m <;> simp [safePaddingOracle]

/-- Result is 0 iff both flags are true. -/
theorem safePaddingOracle_eq_zero_iff (p m : Bool) :
    safePaddingOracle p m = 0 ↔ (p = true ∧ m = true) := by
  cases p <;> cases m <;> simp [safePaddingOracle]

/-- All failure cases give the same (indistinguishable) value. -/
theorem safePaddingOracle_failure_uniform (p1 m1 p2 m2 : Bool)
    (h1 : ¬ (p1 = true ∧ m1 = true)) (h2 : ¬ (p2 = true ∧ m2 = true)) :
    safePaddingOracle p1 m1 = safePaddingOracle p2 m2 := by
  cases p1 <;> cases m1 <;> cases p2 <;> cases m2 <;> simp_all [safePaddingOracle]
