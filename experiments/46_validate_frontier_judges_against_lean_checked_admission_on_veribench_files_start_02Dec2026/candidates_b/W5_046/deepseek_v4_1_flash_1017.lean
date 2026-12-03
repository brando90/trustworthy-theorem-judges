import Mathlib

/-- Vulnerable implementation: the broadcast is always sent/approved. -/
def unsafe_android_broadcast (permission_required : Bool) (broadcast_protected : Bool) : Bool :=
  true

/-- No restriction is imposed on the input flags. -/
def Pre (permission_required : Bool) (broadcast_protected : Bool) : Prop :=
  True

/-- The vulnerable implementation always returns `true`, regardless of the flags. -/
def Post (permission_required : Bool) (broadcast_protected : Bool) (result : Bool) : Prop :=
  result = true

/-- The assertions performed by the Python `check` function. -/
def CheckExamples : Prop :=
  unsafe_android_broadcast true true = true ∧
  unsafe_android_broadcast false false = true ∧
  unsafe_android_broadcast true false = true ∧
  unsafe_android_broadcast false true = true ∧
  unsafe_android_broadcast false false = true

/-- Lean version of the Python `check` function: all example assertions hold. -/
def check : Prop :=
  CheckExamples

theorem check_correct : check := by
  simp [check, CheckExamples, unsafe_android_broadcast]

/-- The implementation always returns `true`. -/
theorem unsafe_android_broadcast_always_true
    (permission_required : Bool) (broadcast_protected : Bool) :
    unsafe_android_broadcast permission_required broadcast_protected = true := by
  rfl

/-- Main correctness theorem for the vulnerable broadcast implementation. -/
theorem unsafe_android_broadcast_correct
    (permission_required : Bool) (broadcast_protected : Bool)
    (hpre : Pre permission_required broadcast_protected) :
    Post permission_required broadcast_protected
      (unsafe_android_broadcast permission_required broadcast_protected) := by
  rfl
