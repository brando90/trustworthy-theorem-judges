import Mathlib

/-- The HMAC length check ignores `message_len` and compares `mac_len`
with `expected_mac_len`, returning `True` exactly when they are equal. -/
def safe_hmac_verify (message_len mac_len expected_mac_len : Int) : Bool :=
  if mac_len = expected_mac_len then true else false

/-- The fixed executable checks from the Python `check` function. -/
def check : Bool :=
  (safe_hmac_verify 10 32 32 == true) &&
  (safe_hmac_verify 10 64 32 == false) &&
  (safe_hmac_verify 10 0 32 == false) &&
  (safe_hmac_verify 10 32 64 == false) &&
  (safe_hmac_verify 0 0 0 == true)

/-- There are no restrictions on the integer inputs. -/
def Pre (message_len mac_len expected_mac_len : Int) : Prop :=
  True

/-- The result is `true` exactly when the supplied MAC length equals the expected
MAC length, and is `false` exactly otherwise.  The `message_len` parameter is
irrelevant. -/
def Post (message_len mac_len expected_mac_len : Int) (res : Bool) : Prop :=
  (res = true ↔ mac_len = expected_mac_len) ∧
  (res = false ↔ mac_len ≠ expected_mac_len)

/-- Main correctness theorem for `safe_hmac_verify`. -/
theorem safe_hmac_verify_correct
    (message_len mac_len expected_mac_len : Int)
    (hPre : Pre message_len mac_len expected_mac_len) :
    Post message_len mac_len expected_mac_len
      (safe_hmac_verify message_len mac_len expected_mac_len) := by
  unfold Post safe_hmac_verify
  by_cases h : mac_len = expected_mac_len
  · simp [h]
  · simp [h]

/-- The fixed examples from the Python `check` function all succeed. -/
theorem check_correct : check = true := by
  decide

