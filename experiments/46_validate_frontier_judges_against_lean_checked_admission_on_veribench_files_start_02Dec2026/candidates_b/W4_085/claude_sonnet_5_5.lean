import Mathlib

/-- Faithful implementation of `safe_ca_verify`. -/
def safe_ca_verify (cert_sig ca_pub_key cert_data : Int) : Bool :=
  decide (cert_sig = ca_pub_key + cert_data)

/-- The `check` function: all fixed examples evaluate as expected. -/
def check : Bool :=
  (safe_ca_verify 15 10 5 == true) &&
  (safe_ca_verify 0 10 5 == false) &&
  (safe_ca_verify 999 10 5 == false) &&
  (safe_ca_verify 0 0 0 == true) &&
  (safe_ca_verify 1 10 5 == false)

/-- Precondition: no constraints on inputs (all integers are allowed). -/
def Pre (cert_sig ca_pub_key cert_data : Int) : Prop := True

/-- Postcondition: result is true iff cert_sig = ca_pub_key + cert_data. -/
def Post (cert_sig ca_pub_key cert_data : Int) (r : Bool) : Prop :=
  (r = true ↔ cert_sig = ca_pub_key + cert_data)

theorem safe_ca_verify_correct (cert_sig ca_pub_key cert_data : Int)
    (h : Pre cert_sig ca_pub_key cert_data) :
    Post cert_sig ca_pub_key cert_data (safe_ca_verify cert_sig ca_pub_key cert_data) := by
  unfold Post safe_ca_verify
  simp

theorem safe_ca_verify_false_iff (cert_sig ca_pub_key cert_data : Int) :
    safe_ca_verify cert_sig ca_pub_key cert_data = false ↔
      cert_sig ≠ ca_pub_key + cert_data := by
  unfold safe_ca_verify
  simp

theorem safe_ca_verify_comm (cert_sig ca_pub_key cert_data : Int) :
    safe_ca_verify cert_sig ca_pub_key cert_data =
      safe_ca_verify cert_sig cert_data ca_pub_key := by
  unfold safe_ca_verify
  rw [Int.add_comm]

theorem check_correct : check = true := by
  decide
