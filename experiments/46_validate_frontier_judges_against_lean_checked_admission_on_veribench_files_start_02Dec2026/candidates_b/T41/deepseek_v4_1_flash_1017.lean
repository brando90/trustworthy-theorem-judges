import Mathlib

-- We model a lowercase ASCII letter by its index in `a`..`z`, i.e. an element of `Fin 26`.
abbrev Letter : Type := Fin 26

-- Shift a letter forward by 5 positions, modulo 26.
def encodeLetter (x : Letter) : Letter :=
  ⟨(x.val + 5) % 26, Nat.mod_lt (x.val + 5) (by decide : 0 < 26)⟩

-- Shift a letter backward by 5 positions, modulo 26.
-- This is represented as adding 21 modulo 26.
def decodeLetter (x : Letter) : Letter :=
  ⟨(x.val + 21) % 26, Nat.mod_lt (x.val + 21) (by decide : 0 < 26)⟩

-- `encode_shift` from the Python source, over lowercase letters.
def encode_shift (s : List Letter) : List Letter :=
  s.map encodeLetter

-- `decode_shift` from the Python source, over lowercase letters.
def decode_shift (s : List Letter) : List Letter :=
  s.map decodeLetter

lemma decode_encode_letter (x : Letter) :
    decodeLetter (encodeLetter x) = x := by
  apply Fin.ext
  fin_cases x <;> norm_num [decodeLetter, encodeLetter]

lemma decode_shift_encode_shift (s : List Letter) :
    decode_shift (encode_shift s) = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
      simp [encode_shift, decode_shift, decode_encode_letter, ih]

/-- The intended input domain: all strings represented by lowercase letters. -/
def Pre (s : List Letter) : Prop := True

/-- Decoding the encoding of a lowercase string recovers the original string. -/
def Post (s out : List Letter) : Prop := out = s

/-- Main correctness theorem: `decode_shift` is a left inverse of `encode_shift`
for lowercase strings. -/
theorem decode_shift_correct (s : List Letter) (h : Pre s) :
    Post s (decode_shift (encode_shift s)) := by
  unfold Post
  exact decode_shift_encode_shift s

theorem encode_shift_length (s : List Letter) :
    (encode_shift s).length = s.length := by
  simp [encode_shift]

theorem decode_shift_length (s : List Letter) :
    (decode_shift s).length = s.length := by
  simp [decode_shift]
