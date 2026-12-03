import Mathlib

abbrev Bytes := List UInt8

def unsafe_copy (dst src : Bytes) : Bytes × Bool :=
  if src.length ≤ dst.length then
    (src ++ List.drop src.length dst, false)
  else
    (List.take dst.length src, true)

def Pre (dst src : Bytes) : Prop := True

def Post (dst src : Bytes) (res : Bytes × Bool) : Prop :=
  (src.length ≤ dst.length ∧ res.2 = false ∧ res.1 = src ++ List.drop src.length dst) ∨
  (dst.length < src.length ∧ res.2 = true ∧ res.1 = List.take dst.length src)

theorem unsafe_copy_correct (dst src : Bytes) :
    Pre dst src ∧ Post dst src (unsafe_copy dst src) := by
  constructor
  · trivial
  · unfold Post
    by_cases h : src.length ≤ dst.length
    · left
      simp [unsafe_copy, h]
    · right
      have h' : dst.length < src.length := Nat.lt_of_not_le h
      simp [unsafe_copy, h, h']

def isSuccess (res : Bytes × Bool) (expected : Bytes) : Bool :=
  decide (res.2 = false) && decide (res.1 = expected)

def isError (res : Bytes × Bool) : Bool :=
  decide (res.2 = true)

def check (candidate : Bytes → Bytes → Bytes × Bool) : Bool :=
  isSuccess (candidate [0, 0, 0] [97, 98, 99]) [97, 98, 99] &&
  isSuccess (candidate [0, 0] [120, 121]) [120, 121] &&
  isSuccess (candidate [104, 101, 108, 108, 111] []) [104, 101, 108, 108, 111] &&
  isSuccess (candidate [122, 105, 112] [116]) [116, 105, 112] &&
  isError (candidate [0] [97, 98])

theorem check_unsafe_copy : check unsafe_copy = true := by
  decide
