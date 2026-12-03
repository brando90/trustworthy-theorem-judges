import Mathlib

def safe_android_broadcast (permission_required broadcast_protected : Bool) : Bool :=
  permission_required && broadcast_protected

def Pre (permission_required broadcast_protected : Bool) : Prop :=
  True

def Post (permission_required broadcast_protected result : Bool) : Prop :=
  result = true ↔ permission_required = true ∧ broadcast_protected = true

def check : Prop :=
  safe_android_broadcast true true = true ∧
  safe_android_broadcast false false = false ∧
  safe_android_broadcast true false = false ∧
  safe_android_broadcast false true = false ∧
  safe_android_broadcast false false = false

theorem check_correct : check := by
  simp [check, safe_android_broadcast]

theorem safe_android_broadcast_correct
    (permission_required broadcast_protected : Bool)
    (hpre : Pre permission_required broadcast_protected) :
    Post permission_required broadcast_protected
      (safe_android_broadcast permission_required broadcast_protected) := by
  cases permission_required <;> cases broadcast_protected <;>
    simp [Post, safe_android_broadcast]
