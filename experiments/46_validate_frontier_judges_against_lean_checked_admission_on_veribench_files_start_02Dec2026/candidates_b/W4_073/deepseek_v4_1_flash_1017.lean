import Mathlib

namespace SafeCookie

/-- For Boolean inputs, return `false` only when both `http_only` and
`is_js_request` are `true`; otherwise return `true`. -/
def safe_cookie_httponly (http_only : Bool) (is_js_request : Bool) : Bool :=
  match http_only with
  | true => Bool.not is_js_request
  | false => true

/-- Fixed examples from the Python `check`, combined into a Boolean result.
A candidate passes exactly when all of these Boolean checks are `true`. -/
def check (candidate : Bool → Bool → Bool) : Bool :=
  (candidate true true == false) &&
  (candidate true false == true) &&
  (candidate false true == true) &&
  (candidate false false == true) &&
  (candidate false false == true)

/-- Precondition for the permission decision: there are no restrictions on the
Boolean inputs. -/
def Pre (http_only : Bool) (is_js_request : Bool) : Prop :=
  True

/-- Postcondition: the result is the Boolean NAND of the inputs, i.e. it is
`false` exactly when both `http_only` and `is_js_request` are `true`. -/
def Post (http_only : Bool) (is_js_request : Bool) (result : Bool) : Prop :=
  result = Bool.not (http_only && is_js_request)

/-- Main correctness theorem for `safe_cookie_httponly`. -/
theorem safe_cookie_httponly_correct (http_only is_js_request : Bool) :
    Pre http_only is_js_request →
      Post http_only is_js_request (safe_cookie_httponly http_only is_js_request) := by
  intro _
  unfold Post safe_cookie_httponly
  cases http_only <;> cases is_js_request <;> rfl

/-- The result is `false` exactly when both inputs are `true`. -/
theorem safe_cookie_httponly_false_iff (http_only is_js_request : Bool) :
    safe_cookie_httponly http_only is_js_request = false ↔
      (http_only = true ∧ is_js_request = true) := by
  cases http_only <;> cases is_js_request <;> simp [safe_cookie_httponly]

/-- The result is `true` exactly when it is not the case that both inputs are `true`. -/
theorem safe_cookie_httponly_true_iff (http_only is_js_request : Bool) :
    safe_cookie_httponly http_only is_js_request = true ↔
      ¬(http_only = true ∧ is_js_request = true) := by
  cases http_only <;> cases is_js_request <;> simp [safe_cookie_httponly]

/-- The fixed examples from `check` hold for `safe_cookie_httponly`. -/
theorem safe_cookie_httponly_satisfies_fixed_examples :
    safe_cookie_httponly true true = false ∧
    safe_cookie_httponly true false = true ∧
    safe_cookie_httponly false true = true ∧
    safe_cookie_httponly false false = true := by
  simp [safe_cookie_httponly]

/-- The Python `check` succeeds on `safe_cookie_httponly`. -/
theorem check_safe_cookie_httponly : check safe_cookie_httponly = true := by
  simp [check, safe_cookie_httponly]

end SafeCookie
