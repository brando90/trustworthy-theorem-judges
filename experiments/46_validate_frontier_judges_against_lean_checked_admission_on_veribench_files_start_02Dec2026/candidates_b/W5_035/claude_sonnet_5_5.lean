import Mathlib

/-- Faithful implementation: the Python function unconditionally returns `True`. -/
def unsafeXfiJump (targetAddr moduleStart moduleEnd : Int) (approvedEntries : List Int) : Bool :=
  true

/-- Precondition: the Python function accepts any inputs. -/
def Pre (targetAddr moduleStart moduleEnd : Int) (approvedEntries : List Int) : Prop := True

/-- Postcondition: the (vulnerable) check approves every request, regardless of whether
the target is an approved entry point or lies inside the module. -/
def Post (targetAddr moduleStart moduleEnd : Int) (approvedEntries : List Int) (r : Bool) : Prop :=
  r = true

/-- Main correctness theorem: the implementation satisfies its specification. -/
theorem unsafeXfiJump_correct (t s e : Int) (a : List Int) :
    Pre t s e a → Post t s e a (unsafeXfiJump t s e a) := by
  intro _
  rfl

/-- The vulnerability: targets that are not approved entry points are still approved. -/
theorem unsafeXfiJump_approves_unapproved (t s e : Int) (a : List Int) (h : t ∉ a) :
    unsafeXfiJump t s e a = true := by
  rfl

/-- There exists a concrete input with a non-approved target that is accepted. -/
theorem unsafeXfiJump_vulnerable :
    ∃ t s e a, t ∉ (a : List Int) ∧ unsafeXfiJump t s e a = true :=
  ⟨0, 134512640, 134516736, [134512896, 134513152], by decide, rfl⟩

/-- The fixed examples from the Python `check`. -/
theorem unsafeXfiJump_examples :
    unsafeXfiJump 134512896 134512640 134516736 [134512896, 134513152] = true ∧
    unsafeXfiJump 3085959168 134512640 134516736 [134512896, 134513152] = true ∧
    unsafeXfiJump 3735928559 134512640 134516736 [134512896, 134513152] = true ∧
    unsafeXfiJump 0 134512640 134516736 [134512896, 134513152] = true ∧
    unsafeXfiJump 0 0 0 [] = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
