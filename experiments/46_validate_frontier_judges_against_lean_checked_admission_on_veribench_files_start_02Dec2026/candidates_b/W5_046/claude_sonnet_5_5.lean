import Mathlib

/-- Faithful implementation: always approves the broadcast. -/
def unsafe_android_broadcast (permission_required broadcast_protected : Bool) : Bool :=
  true

/-- No precondition: any pair of flags is accepted. -/
def Pre (permission_required broadcast_protected : Bool) : Prop := True

/-- Postcondition: the request is always approved, regardless of inputs. -/
def Post (permission_required broadcast_protected : Bool) (result : Bool) : Prop :=
  result = true

/-- Main correctness theorem. -/
theorem unsafe_android_broadcast_correct (p b : Bool) (h : Pre p b) :
    Post p b (unsafe_android_broadcast p b) := by
  simp [Post, unsafe_android_broadcast]

/-- The result is independent of the inputs. -/
theorem unsafe_android_broadcast_const (p b p' b' : Bool) :
    unsafe_android_broadcast p b = unsafe_android_broadcast p' b' := by
  rfl

/-- Even when the broadcast is unprotected and no permission is required, it is approved
(the vulnerability). -/
theorem unsafe_android_broadcast_vulnerable :
    unsafe_android_broadcast false false = true := by
  rfl

/-- The fixed examples from `check`. -/
theorem check_examples :
    unsafe_android_broadcast true true = true ∧
    unsafe_android_broadcast false false = true ∧
    unsafe_android_broadcast true false = true ∧
    unsafe_android_broadcast false true = true := by
  decide
