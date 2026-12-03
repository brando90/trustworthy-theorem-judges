import Mathlib

/-- Model of `safe_u2f_verify`: accept exactly when the supplied signature-validity flag is true,
the challenge matches the signed challenge, and the expected origin matches the signed origin. -/
def safe_u2f_verify
    (expected_origin signed_origin challenge signed_challenge : String)
    (signature_valid : Bool) : Bool :=
  decide
    (signature_valid = true ∧
     challenge = signed_challenge ∧
     expected_origin = signed_origin)

/-- Model of the fixed-example checker.  It returns `true` exactly when all assertions pass. -/
def check
    (candidate : String → String → String → String → Bool → Bool) : Bool :=
  candidate "hash(bank.com)" "hash(bank.com)" "abc123" "abc123" true &&
  ((candidate "hash(bank.com)" "hash(banc.com)" "abc123" "abc123" true) == false) &&
  ((candidate "hash(bank.com)" "hash(bank.com)" "abc123" "xyz999" true) == false) &&
  ((candidate "hash(bank.com)" "hash(bank.com)" "abc123" "abc123" false) == false) &&
  candidate "hash(example.com)" "hash(example.com)" "tok42" "tok42" true

/-- There is no nontrivial precondition for this pure decision function. -/
def Pre
    (_expected_origin _signed_origin _challenge _signed_challenge : String)
    (_signature_valid : Bool) : Prop :=
  True

/-- The result is `true` exactly when all three required checks succeed. -/
def Post
    (expected_origin signed_origin challenge signed_challenge : String)
    (signature_valid : Bool) (result : Bool) : Prop :=
  result = true ↔
    (signature_valid = true ∧
     challenge = signed_challenge ∧
     expected_origin = signed_origin)

theorem safe_u2f_verify_eq_true_iff
    (expected_origin signed_origin challenge signed_challenge : String)
    (signature_valid : Bool) :
    safe_u2f_verify expected_origin signed_origin challenge signed_challenge signature_valid = true ↔
      (signature_valid = true ∧
       challenge = signed_challenge ∧
       expected_origin = signed_origin) := by
  simp [safe_u2f_verify]

theorem safe_u2f_verify_correct
    (expected_origin signed_origin challenge signed_challenge : String)
    (signature_valid : Bool) :
    Pre expected_origin signed_origin challenge signed_challenge signature_valid →
    Post expected_origin signed_origin challenge signed_challenge signature_valid
      (safe_u2f_verify expected_origin signed_origin challenge signed_challenge signature_valid) := by
  intro _
  simp [Post, safe_u2f_verify]

theorem check_safe_u2f_verify_correct :
    check safe_u2f_verify = true := by
  decide
