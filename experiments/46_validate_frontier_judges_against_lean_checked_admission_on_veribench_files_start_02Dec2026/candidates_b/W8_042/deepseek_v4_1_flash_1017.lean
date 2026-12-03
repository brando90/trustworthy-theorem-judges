import Mathlib

namespace SafeKeyGen

/-- The modulus `2**32` used by the Python program. -/
def two32 : Int := (2 : Int) ^ 32

/-- Model of `safe_key_gen`: multiply by `1000000007`, add `fresh_nonce`,
and reduce modulo `2**32` using Euclidean modulo, matching Python's `%` for a
positive modulus. -/
def safe_key_gen (session_id fresh_nonce : Int) : Int :=
  Int.emod (session_id * 1000000007 + fresh_nonce) two32

/-- Model of the Python `check` function.  It returns `true` exactly when all
fixed examples succeed. -/
def check (candidate : Int → Int → Int) : Bool :=
  (candidate 1 100 == 1000000107) &&
  (candidate 3 12 == 3000000033) &&
  (candidate 0 0 == 0) &&
  (candidate 0 1 == 1) &&
  (candidate 2 2 == 2000000016)

/-- There are no restrictions on the integer inputs. -/
def Pre (session_id fresh_nonce : Int) : Prop :=
  True

/-- The result is exactly the Python modulo expression. -/
def Post (session_id fresh_nonce result : Int) : Prop :=
  result = Int.emod (session_id * 1000000007 + fresh_nonce) two32

/-- Unfolding lemma for the implementation. -/
theorem safe_key_gen_unfold (session_id fresh_nonce : Int) :
    safe_key_gen session_id fresh_nonce =
      Int.emod (session_id * 1000000007 + fresh_nonce) two32 := by
  rfl

/-- Main correctness theorem: under `Pre`, the implementation satisfies `Post`. -/
theorem safe_key_gen_correct (session_id fresh_nonce : Int)
    (h : Pre session_id fresh_nonce) :
    Post session_id fresh_nonce (safe_key_gen session_id fresh_nonce) := by
  rfl

/-- The fixed examples in `check` all pass for `safe_key_gen`. -/
theorem check_safe_key_gen : check safe_key_gen = true := by
  decide

end SafeKeyGen
