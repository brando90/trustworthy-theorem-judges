import Mathlib

/-- Faithful implementation: approves every request, ignoring both arguments. -/
def unsafe_oob_auth (msg_id : Int) (has_oob_verification : Bool) : Bool :=
  true

/-- The precondition: any inputs are allowed. -/
def Pre (msg_id : Int) (has_oob_verification : Bool) : Prop := True

/-- The postcondition: the request is always approved, whatever the verification flag. -/
def Post (msg_id : Int) (has_oob_verification : Bool) (result : Bool) : Prop :=
  result = true

/-- Main correctness theorem. -/
theorem unsafe_oob_auth_correct (msg_id : Int) (has_oob_verification : Bool)
    (h : Pre msg_id has_oob_verification) :
    Post msg_id has_oob_verification (unsafe_oob_auth msg_id has_oob_verification) := by
  simp [Post, unsafe_oob_auth]

/-- The result does not depend on the verification flag. -/
theorem unsafe_oob_auth_ignores_verification (msg_id : Int) (a b : Bool) :
    unsafe_oob_auth msg_id a = unsafe_oob_auth msg_id b := by
  simp [unsafe_oob_auth]

/-- The result does not depend on the message id. -/
theorem unsafe_oob_auth_ignores_id (m n : Int) (b : Bool) :
    unsafe_oob_auth m b = unsafe_oob_auth n b := by
  simp [unsafe_oob_auth]

/-- Unsafe: approves even without out-of-band verification. -/
theorem unsafe_oob_auth_approves_unverified (msg_id : Int) :
    unsafe_oob_auth msg_id false = true := by
  simp [unsafe_oob_auth]

/-- The fixed examples from the Python `check`. -/
theorem unsafe_oob_auth_examples :
    unsafe_oob_auth 1 true = true ∧ unsafe_oob_auth 1 false = true ∧
    unsafe_oob_auth 99 false = true ∧ unsafe_oob_auth 0 true = true ∧
    unsafe_oob_auth 99 true = true := by
  simp [unsafe_oob_auth]
