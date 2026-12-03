import Mathlib

/-- Faithful implementation: returns true exactly when the signatures are equal;
the client challenge and server nonce are ignored. -/
def unsafeU2FVerify (client_challenge : Int) (signature : Int)
    (expected_signature : Int) (_server_nonce : Int) : Bool :=
  decide (signature = expected_signature)

/-- Precondition: no constraints on inputs. -/
def Pre (client_challenge signature expected_signature server_nonce : Int) : Prop := True

/-- Postcondition: result is true iff signature equals expected_signature. -/
def Post (client_challenge signature expected_signature server_nonce : Int) (r : Bool) : Prop :=
  r = true ↔ signature = expected_signature

/-- Main correctness theorem. -/
theorem unsafeU2FVerify_correct (c s e n : Int) (h : Pre c s e n) :
    Post c s e n (unsafeU2FVerify c s e n) := by
  unfold Post unsafeU2FVerify
  simp

/-- The client challenge is ignored. -/
theorem unsafeU2FVerify_ignores_challenge (c c' s e n : Int) :
    unsafeU2FVerify c s e n = unsafeU2FVerify c' s e n := rfl

/-- The server nonce is ignored. -/
theorem unsafeU2FVerify_ignores_nonce (c s e n n' : Int) :
    unsafeU2FVerify c s e n = unsafeU2FVerify c s e n' := rfl

/-- Symmetric in the two signatures. -/
theorem unsafeU2FVerify_symm (c s e n : Int) :
    unsafeU2FVerify c s e n = unsafeU2FVerify c e s n := by
  unfold unsafeU2FVerify
  by_cases h : s = e
  · subst h; rfl
  · have h' : ¬ e = s := fun x => h x.symm
    simp [h, h']

/-- Fixed examples. -/
theorem unsafeU2FVerify_examples :
    unsafeU2FVerify 42 57005 57005 99 = true ∧
    unsafeU2FVerify 7 48879 48879 9999 = true ∧
    unsafeU2FVerify 0 0 0 1 = true ∧
    unsafeU2FVerify 1 43981 4660 1 = false ∧
    unsafeU2FVerify 0 0 0 0 = true := by
  unfold unsafeU2FVerify
  decide
