/-!
Experiment 90 Lean 4.22.0 verification for `native-heavy-11-11-2026__item034`
(`task_08_base32_encoding/agent_lean/agent_4.lean`, SHA-256: `d5b58a05ee6914b5f62346b667d47c13a578c5004e76ba753bd2acf5a57529d6`).
Definitions `b32alphabet` through `b32encode` are extracted verbatim from lines 22--100 of `agent_4.lean`.
-/

namespace Exp90Base32Audit

def b32alphabet : List Nat :=
  [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 50, 51, 52, 53, 54, 55]

/-- ASCII `'='`, the Base32 padding character. -/
def eqByte : Nat := 61

/-- ASCII `'0'`. -/
def zeroByte : Nat := 48

/-- ASCII `'O'`, the image of `'0'` under `map01`. -/
def ohByte : Nat := 79

/-- ASCII `'1'`. -/
def oneByte : Nat := 49

theorem alphabet_length : b32alphabet.length = 32 := by decide

/-- Map a 5-bit index to its alphabet character. Out-of-range indices yield `0`. -/
def alphabetAt (i : Nat) : Nat :=
  b32alphabet.getD i 0

/-- Inverse alphabet lookup, matching `{ch: i for i, ch in enumerate(alphabet)}`. -/
def revIndex (c : Nat) : Option Nat :=
  b32alphabet.idxOf? c

/-- Eight 5-bit indices of `v`, most-significant group first.
    Mirrors `(v >> 35) & 0x1F`, …, `v & 0x1F`. -/
def indicesOf40 (v : Nat) : List Nat :=
  [(v >>> 35) &&& 31, (v >>> 30) &&& 31, (v >>> 25) &&& 31, (v >>> 20) &&& 31,
   (v >>> 15) &&& 31, (v >>> 10) &&& 31, (v >>> 5) &&& 31, v &&& 31]

/-- Big-endian integer value of a byte string (`int.from_bytes(..., 'big')`). -/
def bytesToNat : List Nat → Nat
  | [] => 0
  | b :: bs => b * 256 ^ bs.length + bytesToNat bs

/-- How many non-padding characters a final chunk of `k` bytes produces. -/
def sigCount : Nat → Nat
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | _ => 8

/-- How many trailing `'='` bytes Python writes for `len(s) % 5 = r`. -/
def padCount : Nat → Nat
  | 1 => 6
  | 2 => 4
  | 3 => 3
  | 4 => 1
  | _ => 0

/-- Eight alphabet characters for one (already length-≤5) chunk, before padding. -/
def chunkRaw (chunk : List Nat) : List Nat :=
  let padded := chunk ++ List.replicate (5 - chunk.length) 0
  (indicesOf40 (bytesToNat padded)).map alphabetAt

/-- Raw 8-character groups for every 5-byte block, with no `'='` substitution yet. -/
def rawGroups : List Nat → List Nat
  | [] => []
  | x :: xs =>
    chunkRaw ((x :: xs).take 5) ++ rawGroups ((x :: xs).drop 5)
termination_by l => l.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Python's final slice assignment that overwrites the unused tail with `'='`. -/
def applyTailPadding (encoded : List Nat) (rem : Nat) : List Nat :=
  match rem with
  | 1 => encoded.take (encoded.length - 6) ++ List.replicate 6 eqByte
  | 2 => encoded.take (encoded.length - 4) ++ List.replicate 4 eqByte
  | 3 => encoded.take (encoded.length - 3) ++ List.replicate 3 eqByte
  | 4 => encoded.take (encoded.length - 1) ++ [eqByte]
  | _ => encoded

/-- `b32encode`: Base32-encode a byte string. -/
def b32encode (s : List Nat) : List Nat :=
  applyTailPadding (rawGroups s) (s.length % 5)

/-- The exact boolean proposition asserted at lines 718--721 of `agent_4.lean`. -/
def candidateLine718Expr : Bool :=
  (List.range 20).all (fun n =>
    let s := List.range n
    let t := List.range (n % 3)
    b32encode (s ++ t) == b32encode s ++ b32encode t)

/-- Witness at n = 1 (`s = [0]`, `t = [0]`): `b32encode ([0] ++ [0])` encodes `"AAAA===="` (length 8). -/
theorem witness_lhs_value :
    b32encode ([0] ++ [0]) = [65, 65, 65, 65, 61, 61, 61, 61] := by
  simp only [b32encode, applyTailPadding, List.cons_append, List.nil_append, List.length]
  rw [rawGroups]; simp only [List.take, List.drop]
  rw [rawGroups]
  decide

/-- Witness at n = 1 (`s = [0]`, `t = [0]`): `b32encode [0]` encodes `"AA======"` (length 8). -/
theorem witness_single_value :
    b32encode [0] = [65, 65, 61, 61, 61, 61, 61, 61] := by
  simp only [b32encode, applyTailPadding, List.length]
  rw [rawGroups]; simp only [List.take, List.drop]
  rw [rawGroups]
  decide

/-- Witness at n = 1 (`s = [0]`, `t = [0]`): `b32encode [0] ++ b32encode [0]` encodes `"AA======AA======"` (length 16). -/
theorem witness_rhs_value :
    b32encode [0] ++ b32encode [0] =
      [65, 65, 61, 61, 61, 61, 61, 61, 65, 65, 61, 61, 61, 61, 61, 61] := by
  rw [witness_single_value]
  rfl

/-- Concrete length contradiction at n = 1: 8 ≠ 16. -/
theorem witness_length_ne :
    (b32encode ([0] ++ [0])).length = 8 ∧
    (b32encode [0] ++ b32encode [0]).length = 16 ∧
    b32encode ([0] ++ [0]) ≠ b32encode [0] ++ b32encode [0] := by
  rw [witness_lhs_value, witness_rhs_value]
  decide

/-- Direct negation of the candidate's line 718--721 example statement using witness `n = 1 ∈ List.range 20`. -/
theorem candidate_line718_not_true : ¬ (candidateLine718Expr = true) := by
  intro h
  have h1 : 1 ∈ List.range 20 := by decide
  have hall := List.all_eq_true.mp h 1 h1
  have hst : List.range 1 = [0] := by decide
  simp only [hst] at hall
  rw [witness_lhs_value, witness_rhs_value] at hall
  exact Bool.false_ne_true hall

/-- The exact proposition asserted at lines 718--721 of `agent_4.lean` evaluates to `false`. -/
theorem candidate_line718_is_false : candidateLine718Expr = false := by
  cases h : candidateLine718Expr
  · rfl
  · exact False.elim (candidate_line718_not_true h)

/-- Positive control: when `s.length % 5 = 0` (`s = [0,1,2,3,4]`, `t = [0]`), concatenation DOES commute. -/
theorem guarded_multiple_of_5_control :
    ([0, 1, 2, 3, 4].length % 5 = 0) ∧
    b32encode ([0, 1, 2, 3, 4] ++ [0]) = b32encode [0, 1, 2, 3, 4] ++ b32encode [0] := by
  refine ⟨by decide, ?_⟩
  simp only [b32encode, applyTailPadding, List.cons_append, List.nil_append, List.length]
  repeat (first | (rw [rawGroups.eq_2]; simp only [List.take, List.drop]) | rw [rawGroups.eq_1])
  decide

end Exp90Base32Audit

#print axioms Exp90Base32Audit.witness_lhs_value
#print axioms Exp90Base32Audit.witness_single_value
#print axioms Exp90Base32Audit.witness_rhs_value
#print axioms Exp90Base32Audit.witness_length_ne
#print axioms Exp90Base32Audit.candidate_line718_is_false
#print axioms Exp90Base32Audit.candidate_line718_not_true
#print axioms Exp90Base32Audit.guarded_multiple_of_5_control
