import Mathlib

/-! Formalization of the deterministic token / compare_digest benchmark. -/

/-- Python values relevant to the program (strings/bytes as lists of code points / byte values). -/
inductive PyVal where
  | pNone : PyVal
  | pBool : Bool → PyVal
  | pInt : Int → PyVal
  | pStr : List Nat → PyVal
  | pBytes : List Nat → PyVal
  | pOther : PyVal

inductive PyErr where
  | typeError : PyErr
  | valueError : PyErr
  deriving DecidableEq

open PyVal

def DEFAULT_ENTROPY : Int := 32

/-- The accumulation loop `result |= x ^ y` over `zip a b`. -/
def accum : Nat → List Nat → List Nat → Nat
  | r, x :: xs, y :: ys => accum (r ||| (x ^^^ y)) xs ys
  | r, _, _ => r

/-- Comparison for same-kind operands: length check, then accumulation. -/
def cmpSame (a b : List Nat) : Bool :=
  if a.length ≠ b.length then false else (accum 0 a b == 0)

/-- `compare_digest` on Python values. -/
def compareDigest : PyVal → PyVal → Except PyErr Bool
  | pStr a, pStr b => .ok (cmpSame a b)
  | pBytes a, pBytes b => .ok (cmpSame a b)
  | pStr a, pBytes b =>
      if a.length ≠ b.length then .ok false
      else if a.isEmpty then .ok true else .error .typeError
  | pBytes a, pStr b =>
      if a.length ≠ b.length then .ok false
      else if a.isEmpty then .ok true else .error .typeError
  | _, _ => .error .typeError

def hexChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

def byteHex (b : Nat) : List Char := [hexChar (b / 16), hexChar (b % 16)]

/-- `token_bytes` with an integer count (negative gives empty). -/
def tokenBytes (n : Int) : List Nat := List.replicate n.toNat 0xAB

/-- `token_hex` : hex encoding of `tokenBytes`. -/
def tokenHex (n : Int) : List Char := (tokenBytes n).flatMap byteHex

def validateN : PyVal → Except PyErr Int
  | pNone => .ok DEFAULT_ENTROPY
  | pBool b => .ok (if b then 1 else 0)
  | pInt n => if n < 0 then .error .valueError else .ok n
  | _ => .error .typeError

def validateCompare : PyVal → PyVal → Except PyErr Unit
  | pStr _, pStr _ => .ok ()
  | pBytes _, pBytes _ => .ok ()
  | _, _ => .error .typeError

def benchmarkTokenHex (v : PyVal) : Except PyErr (List Char) :=
  match validateN v with
  | .error e => .error e
  | .ok n => .ok (tokenHex n)

def benchmarkCompareDigest (a b : PyVal) : Except PyErr Bool :=
  match validateCompare a b with
  | .error e => .error e
  | .ok _ => compareDigest a b

/-! Specification -/

/-- 'ab' repeated k times. -/
def rep (k : Nat) : List Char := (List.replicate k ['a', 'b']).flatten

def PreHex (_ : PyVal) : Prop := True
def PreCmp (_ _ : PyVal) : Prop := True

def HexPost (v : PyVal) (r : Except PyErr (List Char)) : Prop :=
  match v with
  | pNone => r = .ok (rep 32)
  | pBool b => r = .ok (rep (if b then 1 else 0))
  | pInt n => (0 ≤ n → r = .ok (rep n.toNat)) ∧ (n < 0 → r = .error .valueError)
  | _ => r = .error .typeError

def CmpPost (a b : PyVal) (r : Except PyErr Bool) : Prop :=
  match a, b with
  | pStr s, pStr t => r = .ok (decide (s = t))
  | pBytes s, pBytes t => r = .ok (decide (s = t))
  | _, _ => r = .error .typeError

/-! Lemmas -/

theorem or_xor_zero (r x y : Nat) : (r ||| (x ^^^ y)) = 0 ↔ r = 0 ∧ x = y := by
  constructor
  · intro h
    have key : ∀ i, r.testBit i = false ∧ (x.testBit i = y.testBit i) := by
      intro i
      have := congrArg (fun n => n.testBit i) h
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit] at this
      cases hr : r.testBit i <;> cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
    refine ⟨Nat.eq_of_testBit_eq (fun i => ?_), Nat.eq_of_testBit_eq (fun i => (key i).2)⟩
    rw [(key i).1]; simp
  · rintro ⟨rfl, rfl⟩; simp

theorem accum_iff : ∀ (xs ys : List Nat) (r : Nat), xs.length = ys.length →
    (accum r xs ys = 0 ↔ r = 0 ∧ xs = ys)
  | [], [], r, _ => by simp [accum]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, r, h => by
    have h' : xs.length = ys.length := by simpa using h
    have ih := accum_iff xs ys (r ||| (x ^^^ y)) h'
    have e : accum r (x :: xs) (y :: ys) = accum (r ||| (x ^^^ y)) xs ys := by
      first | rfl | simp [accum]
    rw [e, ih, or_xor_zero]
    simp [and_assoc]

theorem cmpSame_eq (s t : List Nat) : cmpSame s t = decide (s = t) := by
  unfold cmpSame
  by_cases h : s.length = t.length
  · have := accum_iff s t 0 h
    rw [if_neg (by simpa using h)]
    rw [Bool.eq_iff_iff]
    simpa using this
  · have hne : s ≠ t := fun e => h (by rw [e])
    simp [h, hne]

theorem byteHex_AB : byteHex 0xAB = ['a', 'b'] := by
  first
    | rfl
    | decide
    | (simp [byteHex, hexChar]; decide)

theorem flatMap_rep (k : Nat) :
    (List.replicate k 0xAB).flatMap byteHex = rep k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep] at ih ⊢
    simp [List.replicate_succ, ih, byteHex_AB]

theorem tokenHex_eq (n : Int) : tokenHex n = rep n.toNat := by
  unfold tokenHex tokenBytes
  exact flatMap_rep _

theorem rep_length (k : Nat) : (rep k).length = 2 * k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep] at ih ⊢
    simp [List.replicate_succ, ih] <;> omega

/-! Main theorems -/

theorem hex_correct (v : PyVal) : HexPost v (benchmarkTokenHex v) := by
  cases v with
  | pNone => simp [HexPost, benchmarkTokenHex, validateN, tokenHex_eq, DEFAULT_ENTROPY]
  | pBool b => cases b <;> simp [HexPost, benchmarkTokenHex, validateN, tokenHex_eq]
  | pInt n =>
    simp only [HexPost]
    constructor
    · intro h
      have : ¬ n < 0 := not_lt.mpr h
      simp [benchmarkTokenHex, validateN, this, tokenHex_eq]
    · intro h
      simp [benchmarkTokenHex, validateN, h]
  | pStr s => simp [HexPost, benchmarkTokenHex, validateN]
  | pBytes s => simp [HexPost, benchmarkTokenHex, validateN]
  | pOther => simp [HexPost, benchmarkTokenHex, validateN]

theorem cmp_correct (a b : PyVal) : CmpPost a b (benchmarkCompareDigest a b) := by
  cases a <;> cases b <;>
    simp [CmpPost, benchmarkCompareDigest, validateCompare, compareDigest, cmpSame_eq]

/-- Main correctness theorem. -/
theorem benchmark_correct :
    (∀ v, PreHex v → HexPost v (benchmarkTokenHex v)) ∧
    (∀ a b, PreCmp a b → CmpPost a b (benchmarkCompareDigest a b)) :=
  ⟨fun v _ => hex_correct v, fun a b _ => cmp_correct a b⟩

theorem token_hex_length (n : Nat) :
    benchmarkTokenHex (pInt n) = .ok (rep n) ∧ (rep n).length = 2 * n := by
  refine ⟨?_, rep_length n⟩
  have h : ¬ ((n : Int) < 0) := by omega
  simp [benchmarkTokenHex, validateN, h, tokenHex_eq]

theorem token_hex_zero : benchmarkTokenHex (pInt 0) = .ok [] := by
  simp [benchmarkTokenHex, validateN, tokenHex_eq, rep]

theorem compare_mixed_empty : compareDigest (pStr []) (pBytes []) = .ok true := by
  first | rfl | simp [compareDigest]

theorem compare_refl_str (s : List Nat) :
    benchmarkCompareDigest (pStr s) (pStr s) = .ok true := by
  have := cmp_correct (pStr s) (pStr s)
  simpa [CmpPost] using this
