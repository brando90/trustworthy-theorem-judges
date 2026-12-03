import Mathlib

/-! Formalization of key rotation using a supplied signature-status flag. -/

def safe_rotate (_old_key : Int) (new_key : Int) (signed_by_old : Bool) : Option Int :=
  if signed_by_old then some new_key else none

def rotation_accepted (old_key : Int) (new_key : Int) (signed : Bool) : Bool :=
  match safe_rotate old_key new_key signed with
  | some _ => true
  | none => false

inductive RotationAssertionError : Type
| mk : RotationAssertionError

def check (candidate : Int → Int → Bool → Option Int) : Except RotationAssertionError Bool :=
  if candidate 100 200 true = some 200 then
    if candidate 100 200 false = none then
      if candidate 0 0 true = some 0 then
        if rotation_accepted 1 2 true = true then
          if rotation_accepted 1 999 false = false then
            Except.ok true
          else
            Except.error RotationAssertionError.mk
        else
          Except.error RotationAssertionError.mk
      else
        Except.error RotationAssertionError.mk
    else
      Except.error RotationAssertionError.mk
  else
    Except.error RotationAssertionError.mk

def Pre (_old_key _new_key : Int) (_signed_by_old : Bool) : Prop := True

def Post (new_key : Int) (signed_by_old : Bool) (result : Option Int) : Prop :=
  result = if signed_by_old then some new_key else none

def rotation_accepted_post (signed : Bool) (result : Bool) : Prop :=
  result = signed

theorem safe_rotate_correct (old_key new_key : Int) (signed_by_old : Bool) :
    Pre old_key new_key signed_by_old →
    Post new_key signed_by_old (safe_rotate old_key new_key signed_by_old) := by
  intro _
  simp [Post, safe_rotate]

theorem rotation_accepted_correct (old_key new_key : Int) (signed : Bool) :
    Pre old_key new_key signed →
    rotation_accepted_post signed (rotation_accepted old_key new_key signed) := by
  intro _
  cases signed <;> simp [rotation_accepted_post, rotation_accepted, safe_rotate]

theorem check_correct : check safe_rotate = Except.ok true := by
  simp [check, safe_rotate, rotation_accepted]

theorem program_correct :
    (∀ (old_key new_key : Int) (signed : Bool),
      Pre old_key new_key signed →
      Post new_key signed (safe_rotate old_key new_key signed) ∧
      rotation_accepted_post signed (rotation_accepted old_key new_key signed)) ∧
    check safe_rotate = Except.ok true := by
  constructor
  · intro old_key new_key signed _
    constructor
    · simp [Post, safe_rotate]
    · cases signed <;> simp [rotation_accepted_post, rotation_accepted, safe_rotate]
  · exact check_correct
