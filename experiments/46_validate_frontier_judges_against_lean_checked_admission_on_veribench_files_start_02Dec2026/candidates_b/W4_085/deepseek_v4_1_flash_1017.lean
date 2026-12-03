import Mathlib

/-- Returns true iff `cert_sig` equals `ca_pub_key + cert_data`. -/
def safe_ca_verify (cert_sig ca_pub_key cert_data : Int) : Bool :=
  decide (cert_sig = ca_pub_key + cert_data)

/-- Run the fixed examples from the Python `check` function. -/
def check : Bool :=
  (safe_ca_verify 15 10 5 == true) &&
  (safe_ca_verify 0 10 5 == false) &&
  (safe_ca_verify 999 10 5 == false) &&
  (safe_ca_verify 0 0 0 == true) &&
  (safe_ca_verify 1 10 5 == false)

/-- Precondition for `safe_ca_verify`: none. -/
def Pre (cert_sig ca_pub_key cert_data : Int) : Prop :=
  True

/-- Postcondition: the Boolean result is `true` exactly when the integer
equality holds, and `false` exactly when it does not. -/
def Post (cert_sig ca_pub_key cert_data : Int) (result : Bool) : Prop :=
  (result = true ↔ cert_sig = ca_pub_key + cert_data) ∧
  (result = false ↔ cert_sig ≠ ca_pub_key + cert_data)

/-- Correctness of the arithmetic certificate check. -/
theorem safe_ca_verify_correct (cert_sig ca_pub_key cert_data : Int) :
    Pre cert_sig ca_pub_key cert_data →
    Post cert_sig ca_pub_key cert_data
      (safe_ca_verify cert_sig ca_pub_key cert_data) := by
  intro _
  simp [Post, safe_ca_verify]

/-- The fixed examples all succeed. -/
theorem check_correct : check = true := by
  decide
