import Mathlib

/-- Faithful implementation of `safe_u2f_verify`. -/
def safeU2fVerify (expectedOrigin signedOrigin challenge signedChallenge : String)
    (signatureValid : Bool) : Bool :=
  signatureValid && decide (challenge = signedChallenge) && decide (expectedOrigin = signedOrigin)

/-- Precondition: no constraints on inputs. -/
def Pre (_expectedOrigin _signedOrigin _challenge _signedChallenge : String)
    (_signatureValid : Bool) : Prop := True

/-- Postcondition: result is true exactly when all three conditions hold. -/
def Post (expectedOrigin signedOrigin challenge signedChallenge : String)
    (signatureValid : Bool) (result : Bool) : Prop :=
  (result = true ↔ (signatureValid = true ∧ challenge = signedChallenge ∧
    expectedOrigin = signedOrigin))

theorem safeU2fVerify_correct (expectedOrigin signedOrigin challenge signedChallenge : String)
    (signatureValid : Bool)
    (h : Pre expectedOrigin signedOrigin challenge signedChallenge signatureValid) :
    Post expectedOrigin signedOrigin challenge signedChallenge signatureValid
      (safeU2fVerify expectedOrigin signedOrigin challenge signedChallenge signatureValid) := by
  unfold Post safeU2fVerify
  simp [and_assoc]

theorem safeU2fVerify_false_of_invalid (a b c d : String) :
    safeU2fVerify a b c d false = false := by
  simp [safeU2fVerify]

theorem safeU2fVerify_false_of_origin_mismatch (a b c d : String) (s : Bool) (h : a ≠ b) :
    safeU2fVerify a b c d s = false := by
  simp [safeU2fVerify, h]

theorem safeU2fVerify_false_of_challenge_mismatch (a b c d : String) (s : Bool) (h : c ≠ d) :
    safeU2fVerify a b c d s = false := by
  simp [safeU2fVerify, h]

theorem safeU2fVerify_true_refl (a c : String) :
    safeU2fVerify a a c c true = true := by
  simp [safeU2fVerify]
