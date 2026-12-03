import Mathlib

/-- Python's `unsafe_cert_revoke` always returns `True`, regardless of inputs. -/
def unsafe_cert_revoke (cert_serial : Int) (revocation_list : List Int) : Bool :=
  true

/-- No precondition: the unsafe certificate check is intentionally unconstrained. -/
def Pre (cert_serial : Int) (revocation_list : List Int) : Prop :=
  True

/-- The result is always `True`. -/
def Post (cert_serial : Int) (revocation_list : List Int) (result : Bool) : Prop :=
  result = true

/-- Main correctness theorem: under the precondition, the implementation satisfies the postcondition. -/
theorem unsafe_cert_revoke_correct
    (cert_serial : Int) (revocation_list : List Int)
    (hpre : Pre cert_serial revocation_list) :
    Post cert_serial revocation_list (unsafe_cert_revoke cert_serial revocation_list) := by
  simp [Post, unsafe_cert_revoke]

/-- The function always returns `True`. -/
theorem unsafe_cert_revoke_always_true
    (cert_serial : Int) (revocation_list : List Int) :
    unsafe_cert_revoke cert_serial revocation_list = true := by
  rfl

/-- Lean model of the Python `check` function's assertions. -/
def check : Bool :=
  (unsafe_cert_revoke 5 [5, 10] == true) &&
  (unsafe_cert_revoke 99 [] == true) &&
  (unsafe_cert_revoke 5 [] == true) &&
  (unsafe_cert_revoke 1 [5] == true) &&
  (unsafe_cert_revoke 1 [5, 10] == true)

/-- The fixed examples all pass. -/
theorem check_correct : check = true := by
  simp [check, unsafe_cert_revoke]
