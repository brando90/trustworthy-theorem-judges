import Mathlib

/-- Faithful implementation of the Python predicate. -/
def safe_android_broadcast (permission_required broadcast_protected : Bool) : Bool :=
  permission_required && broadcast_protected

/-- Precondition: no constraints on boolean flags. -/
def Pre (permission_required broadcast_protected : Bool) : Prop := True

/-- Postcondition: result is true exactly when both flags are true. -/
def Post (permission_required broadcast_protected : Bool) (result : Bool) : Prop :=
  result = true ↔ (permission_required = true ∧ broadcast_protected = true)

theorem safe_android_broadcast_correct (p b : Bool) (h : Pre p b) :
    Post p b (safe_android_broadcast p b) := by
  unfold Post safe_android_broadcast
  simp

theorem safe_android_broadcast_examples :
    safe_android_broadcast true true = true ∧
    safe_android_broadcast false false = false ∧
    safe_android_broadcast true false = false ∧
    safe_android_broadcast false true = false := by
  decide

theorem safe_android_broadcast_comm (p b : Bool) :
    safe_android_broadcast p b = safe_android_broadcast b p := by
  unfold safe_android_broadcast
  cases p <;> cases b <;> rfl

theorem safe_android_broadcast_true_implies (p b : Bool)
    (h : safe_android_broadcast p b = true) : p = true ∧ b = true := by
  unfold safe_android_broadcast at h
  simpa using h
