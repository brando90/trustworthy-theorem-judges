import Mathlib

/-- The unsafe `setuid` implementation: it approves every request,
    regardless of the caller's current uid or the requested target uid. -/
def unsafe_setuid (current_uid target_uid : Int) : Bool :=
  true

/-- The fixed examples from the Python `check` function, represented as a proposition. -/
def check : Prop :=
  unsafe_setuid 0 1000 = true ∧
  unsafe_setuid 1001 0 = true ∧
  unsafe_setuid 1001 1002 = true ∧
  unsafe_setuid 0 0 = true ∧
  unsafe_setuid 1 1 = true

/-- Precondition: no restriction is imposed on the uid arguments. -/
def Pre (current_uid target_uid : Int) : Prop :=
  True

/-- Postcondition: `unsafe_setuid` always returns `true`. -/
def Post (current_uid target_uid : Int) (result : Bool) : Prop :=
  result = true

theorem unsafe_setuid_returns_true (current_uid target_uid : Int) :
    unsafe_setuid current_uid target_uid = true := by
  rfl

theorem unsafe_setuid_correct (current_uid target_uid : Int) :
    Pre current_uid target_uid ->
      Post current_uid target_uid (unsafe_setuid current_uid target_uid) := by
  intro _
  simp [Post, unsafe_setuid]

theorem check_correct : check := by
  simp [check, unsafe_setuid]
