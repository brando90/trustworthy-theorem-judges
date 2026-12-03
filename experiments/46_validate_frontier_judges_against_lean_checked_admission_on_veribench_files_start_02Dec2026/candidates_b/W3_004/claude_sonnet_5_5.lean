import Mathlib

/-- Faithful implementation: compares mac_len with expected_mac_len, ignoring message_len. -/
def safe_hmac_verify (message_len mac_len expected_mac_len : Int) : Bool :=
  decide (mac_len = expected_mac_len)

/-- Precondition: no constraints on inputs. -/
def Pre (message_len mac_len expected_mac_len : Int) : Prop := True

/-- Postcondition: result is true exactly when mac_len equals expected_mac_len. -/
def Post (message_len mac_len expected_mac_len : Int) (r : Bool) : Prop :=
  (r = true ↔ mac_len = expected_mac_len)

theorem safe_hmac_verify_correct (message_len mac_len expected_mac_len : Int)
    (h : Pre message_len mac_len expected_mac_len) :
    Post message_len mac_len expected_mac_len
      (safe_hmac_verify message_len mac_len expected_mac_len) := by
  unfold Post safe_hmac_verify
  simp

/-- The message length is ignored. -/
theorem safe_hmac_verify_ignores_message_len (m1 m2 a b : Int) :
    safe_hmac_verify m1 a b = safe_hmac_verify m2 a b := by
  rfl

/-- Symmetry. -/
theorem safe_hmac_verify_symm (m a b : Int) :
    safe_hmac_verify m a b = safe_hmac_verify m b a := by
  unfold safe_hmac_verify
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun e => h e.symm
    simp [h, h']

/-- Fixed examples from the Python `check`. -/
theorem safe_hmac_verify_examples :
    safe_hmac_verify 10 32 32 = true ∧
    safe_hmac_verify 10 64 32 = false ∧
    safe_hmac_verify 10 0 32 = false ∧
    safe_hmac_verify 10 32 64 = false ∧
    safe_hmac_verify 0 0 0 = true := by
  unfold safe_hmac_verify
  decide
