import Mathlib

/-- Faithful translation: always approves. -/
def unsafe_cert_revoke (cert_serial : Int) (revocation_list : List Int) : Bool :=
  true

/-- Precondition: no constraints. -/
def Pre (cert_serial : Int) (revocation_list : List Int) : Prop := True

/-- Postcondition: the request is approved, regardless of the revocation list. -/
def Post (cert_serial : Int) (revocation_list : List Int) (r : Bool) : Prop :=
  r = true

theorem unsafe_cert_revoke_correct (c : Int) (l : List Int) :
    Pre c l → Post c l (unsafe_cert_revoke c l) := by
  intro _
  rfl

/-- Even revoked certificates are approved (documents the unsafe behaviour). -/
theorem unsafe_cert_revoke_approves_revoked (c : Int) (l : List Int) (h : c ∈ l) :
    unsafe_cert_revoke c l = true := by
  rfl

/-- The result is independent of the inputs. -/
theorem unsafe_cert_revoke_const (c d : Int) (l m : List Int) :
    unsafe_cert_revoke c l = unsafe_cert_revoke d m := by
  rfl

/-- The fixed examples from `check()`. -/
theorem unsafe_cert_revoke_examples :
    unsafe_cert_revoke 5 [5, 10] = true ∧
    unsafe_cert_revoke 99 [] = true ∧
    unsafe_cert_revoke 5 [] = true ∧
    unsafe_cert_revoke 1 [5] = true ∧
    unsafe_cert_revoke 1 [5, 10] = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
