import Mathlib

/-- Argument type for the token count, modeling Python values:
    `None`, an integer-like object (including `bool`, represented as `Int`),
    or an unsupported object. -/
inductive CountArg where
  | none : CountArg
  | int : Int → CountArg
  | other : CountArg
deriving Repr, DecidableEq

/-- Operand type for `compare_digest`: bytes, str, or an unsupported value. -/
inductive Operand where
  | bytes : List UInt8 → Operand
  | str : String → Operand
  | other : Operand
deriving Repr, DecidableEq

def DEFAULT_ENTROPY : Nat := 32

/-- `'ab'` repeated `k` times. -/
def abString (k : Nat) : String :=
  String.mk (List.join (List.replicate k ['a', 'b']))

/-- Expected output of `benchmark_token_hex` under the precondition. -/
def expectedHex : CountArg → String
  | .none => abString DEFAULT_ENTROPY
  | .int k => abString k.toNat
  | .other => ""  -- unreachable when Pre holds

/-- Boolean equality on operands, returning `false` for mixed types. -/
def operEq : Operand → Operand → Bool
  | .str s1, .str s2 => s1 == s2
  | .bytes b1, .bytes b2 => b1 == b2
  | _, _ => false

/-- Validation used by `benchmark_token_hex`. -/
def validate_nbytes : CountArg → Except String Int
  | .none => .ok (DEFAULT_ENTROPY : Int)
  | .int k =>
      if k < 0 then
        .error "ValueError: nbytes must be non-negative"
      else
        .ok k
  | .other => .error "TypeError: nbytes must be an integer"

/-- Deterministic stand-in for `token_bytes`: `0xAB` repeated `k` times
    (empty for negative counts). -/
def token_bytes : CountArg → Except String (List UInt8)
  | .none => .ok (List.replicate DEFAULT_ENTROPY 0xAB)
  | .int k => .ok (List.replicate k.toNat 0xAB)
  | .other => .error "TypeError: unsupported count"

/-- Deterministic stand-in for `token_hex`: `"ab"` repeated `k` times. -/
def token_hex : CountArg → Except String String
  | .none => .ok (abString DEFAULT_ENTROPY)
  | .int k => .ok (abString k.toNat)
  | .other => .error "TypeError: unsupported count"

/-- Validation used by `benchmark_compare_digest`. -/
def validate_compare_args : Operand → Operand → Except String Unit
  | .str _, .str _ => .ok ()
  | .bytes _, .bytes _ => .ok ()
  | _, _ => .error "TypeError: compare_digest requires both args to be same type"

/-- Raw `compare_digest`. For same-type operands it returns equality.
    For mixed types it follows the Python control flow: length mismatch ⇒ `false`,
    both empty ⇒ `true`, otherwise a `TypeError` (simulated as `error`). -/
def compare_digest_raw : Operand → Operand → Except String Bool
  | .str s1, .str s2 => .ok (s1 == s2)
  | .bytes b1, .bytes b2 => .ok (b1 == b2)
  | .bytes b1, .str s2 =>
      if b1.length ≠ s2.data.length then
        .ok false
      else if b1.length = 0 then
        .ok true
      else
        .error "TypeError: unsupported operand type(s) for ^"
  | .str s1, .bytes b2 =>
      if s1.data.length ≠ b2.length then
        .ok false
      else if s1.data.length = 0 then
        .ok true
      else
        .error "TypeError: unsupported operand type(s) for ^"
  | _, _ => .error "TypeError: unsupported operand types"

/-- Main token benchmark. -/
def benchmark_token_hex (n : CountArg) : Except String String :=
  match validate_nbytes n with
  | .error e => .error e
  | .ok k => token_hex (.int k)

/-- Main comparison benchmark. -/
def benchmark_compare_digest (a b : Operand) : Except String Bool :=
  match validate_compare_args a b with
  | .error e => .error e
  | .ok () => compare_digest_raw a b

/-- Precondition for the combined benchmark:
    * `n` is either `None` or a non-negative integer (represented as a natural cast to `Int`);
    * `a` and `b` are both `str` or both `bytes`. -/
def Pre (n : CountArg) (a b : Operand) : Prop :=
  (n = .none ∨ ∃ m : Nat, n = .int (m : Int)) ∧
  ((∃ s1 s2 : String, a = .str s1 ∧ b = .str s2) ∨
   (∃ bs1 bs2 : List UInt8, a = .bytes bs1 ∧ b = .bytes bs2))

/-- Postcondition for the combined benchmark. -/
def Post (n : CountArg) (a b : Operand)
    (hexRes : Except String String) (cmpRes : Except String Bool) : Prop :=
  hexRes = .ok (expectedHex n) ∧
  cmpRes = .ok (operEq a b)

/-- Main correctness theorem for the benchmark functions. -/
theorem benchmark_correct (n : CountArg) (a b : Operand) (hPre : Pre n a b) :
    Post n a b (benchmark_token_hex n) (benchmark_compare_digest a b) := by
  unfold Post
  rcases hPre with ⟨hn, hab⟩
  constructor
  · -- Correctness of `benchmark_token_hex`
    rcases hn with rfl | ⟨m, rfl⟩
    · simp [benchmark_token_hex, validate_nbytes, token_hex, expectedHex, DEFAULT_ENTROPY]
    · have hm : ¬ ((m : Int) < 0) := by omega
      simp [benchmark_token_hex, validate_nbytes, hm, token_hex, expectedHex]
  · -- Correctness of `benchmark_compare_digest`
    rcases hab with ⟨s1, s2, rfl, rfl⟩ | ⟨bs1, bs2, rfl, rfl⟩
    · simp [benchmark_compare_digest, validate_compare_args, compare_digest_raw, operEq]
    · simp [benchmark_compare_digest, validate_compare_args, compare_digest_raw, operEq]
