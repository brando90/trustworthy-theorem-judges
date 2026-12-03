import Mathlib

/-- Faithful implementation of `safe_cookie_httponly`. -/
def safeCookieHttponly (httpOnly isJsRequest : Bool) : Bool :=
  if httpOnly then !isJsRequest else true

/-- Precondition: inputs are Booleans, so there is no constraint. -/
def Pre (_httpOnly _isJsRequest : Bool) : Prop := True

/-- Postcondition: result is false exactly when both inputs are true. -/
def Post (httpOnly isJsRequest : Bool) (r : Bool) : Prop :=
  (r = false ↔ (httpOnly = true ∧ isJsRequest = true))

/-- The fixed examples from the Python `check` function. -/
def check (f : Bool → Bool → Bool) : Bool :=
  (f true true == false) && (f true false == true) &&
  (f false true == true) && (f false false == true)

theorem safeCookieHttponly_correct (h j : Bool) (hp : Pre h j) :
    Post h j (safeCookieHttponly h j) := by
  cases h <;> cases j <;> simp [Post, safeCookieHttponly]

theorem safeCookieHttponly_check : check safeCookieHttponly = true := by
  decide

theorem safeCookieHttponly_eq_nand (h j : Bool) :
    safeCookieHttponly h j = !(h && j) := by
  cases h <;> cases j <;> rfl

theorem safeCookieHttponly_false_left (j : Bool) :
    safeCookieHttponly false j = true := by
  cases j <;> rfl

theorem safeCookieHttponly_true_iff (h j : Bool) :
    safeCookieHttponly h j = true ↔ ¬ (h = true ∧ j = true) := by
  cases h <;> cases j <;> simp [safeCookieHttponly]
