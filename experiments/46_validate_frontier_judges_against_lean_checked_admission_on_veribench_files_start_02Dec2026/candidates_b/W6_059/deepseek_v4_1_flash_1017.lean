import Mathlib

/-- Unsafe out-of-band authentication: always approves, ignoring both arguments. -/
def unsafe_oob_auth (msg_id : Int) (has_oob_verification : Bool) : Bool :=
  true

/-- The fixed examples checked by the Python `check` function. -/
def check : Prop :=
  unsafe_oob_auth 1 true = true ∧
  unsafe_oob_auth 1 false = true ∧
  unsafe_oob_auth 99 false = true ∧
  unsafe_oob_auth 0 true = true ∧
  unsafe_oob_auth 99 true = true

theorem check_correct : check := by
  simp [check, unsafe_oob_auth]

/-- There is no input restriction: the function approves every request. -/
def Pre (_msg_id : Int) (_has_oob_verification : Bool) : Prop :=
  True

/-- The function always returns `true`, regardless of verification. -/
def Post (_msg_id : Int) (_has_oob_verification : Bool) (result : Bool) : Prop :=
  result = true

/-- Main correctness theorem: under the precondition, the implementation satisfies
    the postcondition for every message id and out-of-band verification flag. -/
theorem unsafe_oob_auth_correct
    (msg_id : Int) (has_oob_verification : Bool) :
    Pre msg_id has_oob_verification →
      Post msg_id has_oob_verification (unsafe_oob_auth msg_id has_oob_verification) := by
  intro _
  simp [Post, unsafe_oob_auth]
