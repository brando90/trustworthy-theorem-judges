import Mathlib

/-- Model of `unsafe_copy`: returns the final contents of `dst` and a flag
telling whether `IndexError` was raised (dst is still modified in that case). -/
def unsafeCopy : List UInt8 → List UInt8 → List UInt8 × Bool
  | d, [] => (d, false)
  | [], _ :: _ => ([], true)
  | _ :: d, b :: s => ((b :: (unsafeCopy d s).1), (unsafeCopy d s).2)

def Pre (dst src : List UInt8) : Prop := True

def Post (dst src : List UInt8) (res : List UInt8 × Bool) : Prop :=
  res.1 = src.take dst.length ++ dst.drop src.length ∧
  res.1.length = dst.length ∧
  (res.2 = true ↔ dst.length < src.length)

theorem unsafeCopy_fst (s : List UInt8) :
    ∀ d : List UInt8, (unsafeCopy d s).1 = s.take d.length ++ d.drop s.length := by
  induction s with
  | nil => intro d; simp [unsafeCopy]
  | cons b s ih =>
    intro d
    cases d with
    | nil => simp [unsafeCopy]
    | cons a d => simp [unsafeCopy, ih]

theorem unsafeCopy_snd (s : List UInt8) :
    ∀ d : List UInt8, (unsafeCopy d s).2 = decide (d.length < s.length) := by
  induction s with
  | nil => intro d; simp [unsafeCopy]
  | cons b s ih =>
    intro d
    cases d with
    | nil => simp [unsafeCopy]
    | cons a d => simp [unsafeCopy, ih]

theorem unsafeCopy_correct (dst src : List UInt8) (h : Pre dst src) :
    Post dst src (unsafeCopy dst src) := by
  refine ⟨unsafeCopy_fst src dst, ?_, ?_⟩
  · rw [unsafeCopy_fst]
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · rw [unsafeCopy_snd]
    simp

example : unsafeCopy [0,0,0] [1,2,3] = ([1,2,3], false) := by decide
example : unsafeCopy [1,2,3] [9] = ([9,2,3], false) := by decide
example : unsafeCopy [0] [1,2] = ([1], true) := by decide
