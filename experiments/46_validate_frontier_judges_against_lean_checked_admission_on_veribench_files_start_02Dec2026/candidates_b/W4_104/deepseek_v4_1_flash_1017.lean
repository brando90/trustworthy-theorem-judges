import Mathlib

/-- The Python `unsafeGuardReuse` function: it approves every request without
inspecting the guard node or the recent guard list. -/
def unsafeGuardReuse (guard_node : Int) (recent_guards : List Int) : Bool :=
  true

/-- Precondition for `unsafeGuardReuse`: there are no restrictions. -/
def Pre (guard_node : Int) (recent_guards : List Int) : Prop :=
  True

/-- Postcondition for `unsafeGuardReuse`: the request is approved. -/
def Post (guard_node : Int) (recent_guards : List Int) (result : Bool) : Prop :=
  result = true

/-- Main correctness theorem: `unsafeGuardReuse` always approves requests. -/
theorem unsafeGuardReuse_correct
    (guard_node : Int) (recent_guards : List Int) :
    Pre guard_node recent_guards ->
    Post guard_node recent_guards (unsafeGuardReuse guard_node recent_guards) := by
  intro _h
  rfl

/-- The Python `check` routine, represented as a Boolean test that all fixed
examples pass. -/
def check : Bool :=
  unsafeGuardReuse 5 [5, 6, 7] &&
  unsafeGuardReuse 5 [] &&
  unsafeGuardReuse 99 [1, 2, 3] &&
  unsafeGuardReuse 0 [] &&
  unsafeGuardReuse 5 [5]

/-- The fixed examples in the Python `check` function all succeed. -/
theorem check_correct : check = true := by
  simp [check, unsafeGuardReuse]

/-- The individual assertions from the Python source. -/
theorem check_examples :
    unsafeGuardReuse 5 [5, 6, 7] = true ∧
    unsafeGuardReuse 5 [] = true ∧
    unsafeGuardReuse 99 [1, 2, 3] = true ∧
    unsafeGuardReuse 0 [] = true ∧
    unsafeGuardReuse 5 [5] = true := by
  simp [unsafeGuardReuse]
