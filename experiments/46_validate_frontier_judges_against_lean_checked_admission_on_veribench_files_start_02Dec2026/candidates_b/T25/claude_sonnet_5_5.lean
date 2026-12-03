import Mathlib

/-- Return `new_key` when `signed_by_old` is true, otherwise `none`. -/
def safe_rotate (_old_key : Int) (new_key : Int) (signed_by_old : Bool) : Option Int :=
  if signed_by_old then some new_key else none

/-- Whether `safe_rotate` returns a non-`none` key. -/
def rotation_accepted (old_key new_key : Int) (signed : Bool) : Bool :=
  (safe_rotate old_key new_key signed).isSome

/-- The `check` function: the fixed examples, as a Boolean. -/
def check (candidate : Int → Int → Bool → Option Int) : Bool :=
  decide (candidate 100 200 true = some 200) &&
  decide (candidate 100 200 false = none) &&
  decide (candidate 0 0 true = some 0) &&
  rotation_accepted 1 2 true &&
  !(rotation_accepted 1 999 false)

/-- Precondition: no restrictions on inputs. -/
def Pre (_old_key _new_key : Int) (_signed : Bool) : Prop := True

/-- Postcondition for `safe_rotate`. -/
def Post (old_key new_key : Int) (signed : Bool) (r : Option Int) : Prop :=
  (signed = true → r = some new_key) ∧
  (signed = false → r = none) ∧
  (rotation_accepted old_key new_key signed = signed)

theorem safe_rotate_correct (old_key new_key : Int) (signed : Bool)
    (h : Pre old_key new_key signed) :
    Post old_key new_key signed (safe_rotate old_key new_key signed) := by
  cases signed <;> simp [Post, safe_rotate, rotation_accepted]

theorem safe_rotate_ignores_old (a b new_key : Int) (s : Bool) :
    safe_rotate a new_key s = safe_rotate b new_key s := by
  cases s <;> simp [safe_rotate]

theorem rotation_accepted_iff (old_key new_key : Int) (s : Bool) :
    rotation_accepted old_key new_key s = s := by
  cases s <;> simp [rotation_accepted, safe_rotate]

theorem check_safe_rotate : check safe_rotate = true := by
  decide +kernel
