import Mathlib

/-- A prefix test on lists of characters. -/
def startsWithChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, d :: ds =>
      if c = d then startsWithChars cs ds else false

/-- Python `safe_redirect`: True iff the URL starts with `"https://" ++ allowed_host`. -/
def safe_redirect (redirect_url allowed_host : String) : Bool :=
  startsWithChars ("https://" ++ allowed_host).toList redirect_url.toList

/-- The precondition is vacuous: the function is total. -/
def Pre (_redirect_url _allowed_host : String) : Prop := True

/-- The postcondition specifies the intended prefix behavior. -/
def Post (redirect_url allowed_host : String) (out : Bool) : Prop :=
  out = true ↔
    startsWithChars ("https://" ++ allowed_host).toList redirect_url.toList = true

/-- Main correctness theorem for `safe_redirect`. -/
theorem safe_redirect_correct (redirect_url allowed_host : String) :
    Pre redirect_url allowed_host ∧
      Post redirect_url allowed_host (safe_redirect redirect_url allowed_host) := by
  constructor
  · unfold Pre
    trivial
  · unfold Post safe_redirect
    exact Iff.rfl

/-- The assertions from Python's `check`, represented as a proposition. -/
def check : Prop :=
  safe_redirect "https://bank.com/dashboard" "bank.com" = true ∧
  safe_redirect "https://bank.com/" "bank.com" = true ∧
  safe_redirect "https://evil.com/phish" "bank.com" = false ∧
  safe_redirect "http://bank.com/page" "bank.com" = false ∧
  safe_redirect "" "bank.com" = false

/-- The fixed examples all satisfy the intended assertions. -/
theorem check_correct : check := by
  unfold check
  constructor
  · rfl
  · constructor
    · rfl
    · constructor
      · rfl
      · constructor
        · rfl
        · rfl
