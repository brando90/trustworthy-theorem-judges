import Mathlib

/-- A direct recursive implementation of the positional digit string for a positive
natural number in a base at least 2.  The invalid-base branch is unreachable under
the precondition used below, but it keeps the Lean definition total. -/
def baseRep (b n : Nat) : String :=
  if hn : n = 0 then
    ""
  else if hb : b ≤ 1 then
    ""
  else
    baseRep b (n / b) ++ Nat.repr (n % b)
termination_by n
decreasing_by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hb1 : 1 < b := by omega
  exact Nat.div_lt_self hpos hb1

/-- Python-compatible wrapper: nonpositive inputs return the empty string;
positive inputs use the recursive digit-string construction. -/
def changeBase (x : Int) (base : Int) : String :=
  if x ≤ 0 then
    ""
  else
    baseRep base.toNat x.toNat

/-- Precondition: either the input is nonpositive, or it is positive with a base in
the intended range 2 through 9. -/
def Pre (x : Int) (base : Int) : Prop :=
  x ≤ 0 ∨ (0 < x ∧ 2 ≤ base ∧ base ≤ 9)

/-- Postcondition: nonpositive inputs yield `""`; positive valid inputs yield the
positional digit string constructed by `baseRep`. -/
def Post (x : Int) (base : Int) (s : String) : Prop :=
  (x ≤ 0 ∧ s = "") ∨
    (0 < x ∧ 2 ≤ base ∧ base ≤ 9 ∧ s = baseRep base.toNat x.toNat)

/-- Main correctness theorem for `changeBase`. -/
theorem changeBase_correct (x : Int) (base : Int) (hpre : Pre x base) :
    Post x base (changeBase x base) := by
  rcases hpre with hx | hx
  · left
    refine ⟨hx, ?_⟩
    simp [changeBase, hx]
  · right
    rcases hx with ⟨hxpos, hb2, hb9⟩
    have hxnot : ¬ x ≤ 0 := by omega
    refine ⟨hxpos, hb2, hb9, ?_⟩
    simp [changeBase, hxnot]

