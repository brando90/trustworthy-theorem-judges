import Mathlib

/-- Faithful implementation of the Python function. -/
def safe_ocsp_stapled (cert_serial : Int) (stapled_response : Int) (server_domain : Int) : Bool × Bool :=
  let cert_valid := decide (stapled_response > 0)
  let ca_learns_visit := false
  (cert_valid, ca_learns_visit)

/-- Precondition: no restrictions on inputs. -/
def Pre (cert_serial : Int) (stapled_response : Int) (server_domain : Int) : Prop := True

/-- Postcondition: accepted iff stapled response positive; CA never learns of the visit. -/
def Post (cert_serial : Int) (stapled_response : Int) (server_domain : Int) (r : Bool × Bool) : Prop :=
  (r.1 = true ↔ stapled_response > 0) ∧ r.2 = false

theorem safe_ocsp_stapled_correct (c s d : Int) (h : Pre c s d) :
    Post c s d (safe_ocsp_stapled c s d) := by
  unfold Post safe_ocsp_stapled
  simp

theorem safe_ocsp_stapled_ca_never_learns (c s d : Int) :
    (safe_ocsp_stapled c s d).2 = false := by
  simp [safe_ocsp_stapled]

theorem safe_ocsp_stapled_independent (c1 c2 s d1 d2 : Int) :
    safe_ocsp_stapled c1 s d1 = safe_ocsp_stapled c2 s d2 := by
  simp [safe_ocsp_stapled]

theorem safe_ocsp_stapled_examples :
    safe_ocsp_stapled 123 1 456 = (true, false) ∧
    safe_ocsp_stapled 123 0 456 = (false, false) ∧
    safe_ocsp_stapled 999 100 1 = (true, false) ∧
    safe_ocsp_stapled 0 0 0 = (false, false) ∧
    safe_ocsp_stapled 1 1 1 = (true, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
