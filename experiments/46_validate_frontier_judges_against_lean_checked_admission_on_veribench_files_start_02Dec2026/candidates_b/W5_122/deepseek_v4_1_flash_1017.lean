import Mathlib

/-- Teaching model for the U2F verification function. It returns whether the supplied
signature equals the expected signature, ignoring the client challenge and server nonce. -/
def unsafeU2FVerify
    (client_challenge : Int)
    (signature : Int)
    (expected_signature : Int)
    (server_nonce : Int) : Bool :=
  signature == expected_signature

/-- Precondition: no restriction is imposed; all supplied integers are allowed. -/
def Pre
    (client_challenge : Int)
    (signature : Int)
    (expected_signature : Int)
    (server_nonce : Int) : Prop :=
  True

/-- Postcondition: the returned Boolean is true exactly when the supplied signature equals
the expected signature; the challenge and nonce are irrelevant. -/
def Post
    (client_challenge : Int)
    (signature : Int)
    (expected_signature : Int)
    (server_nonce : Int)
    (result : Bool) : Prop :=
  result = true ↔ signature = expected_signature

/-- The Python `check` function, expressed as a Boolean conjunction of the fixed tests.
It returns `true` exactly when all assertions about the candidate pass. -/
def check (candidate : Int → Int → Int → Int → Bool) : Bool :=
  (candidate 42 57005 57005 99 == true) &&
  (candidate 7 48879 48879 9999 == true) &&
  (candidate 0 0 0 1 == true) &&
  (candidate 1 43981 4660 1 == false) &&
  (candidate 0 0 0 0 == true)

/-- Correctness of the implemented unsafe verifier with respect to `Pre` and `Post`. -/
theorem unsafeU2FVerify_correct
    (client_challenge : Int)
    (signature : Int)
    (expected_signature : Int)
    (server_nonce : Int) :
    Pre client_challenge signature expected_signature server_nonce →
      Post client_challenge signature expected_signature server_nonce
        (unsafeU2FVerify client_challenge signature expected_signature server_nonce) := by
  intro _
  unfold Post unsafeU2FVerify
  simp

/-- The fixed test suite accepts `unsafeU2FVerify`, corresponding to the final Python assert. -/
theorem check_unsafeU2FVerify :
    check unsafeU2FVerify = true := by
  decide
