import Mathlib

def unsafeTaintedPtr (appPtr : Int) (sharedBuf : List Int) (slot : Int) : Bool × List Int :=
  if slot < 0 ∨ slot ≥ (sharedBuf.length : Int) then
    (false, sharedBuf)
  else
    (true, sharedBuf.set slot.toNat appPtr)

def Pre (appPtr : Int) (sharedBuf : List Int) (slot : Int) : Prop := True

def Post (appPtr : Int) (sharedBuf : List Int) (slot : Int) (r : Bool × List Int) : Prop :=
  (r.1 = true ↔ (0 ≤ slot ∧ slot < (sharedBuf.length : Int))) ∧
  r.2.length = sharedBuf.length ∧
  (r.1 = true → r.2[slot.toNat]? = some appPtr) ∧
  (r.1 = true → ∀ j : Nat, j ≠ slot.toNat → r.2[j]? = sharedBuf[j]?) ∧
  (r.1 = false → r.2 = sharedBuf)

theorem unsafeTaintedPtr_correct (appPtr : Int) (sharedBuf : List Int) (slot : Int)
    (h : Pre appPtr sharedBuf slot) :
    Post appPtr sharedBuf slot (unsafeTaintedPtr appPtr sharedBuf slot) := by
  unfold unsafeTaintedPtr Post
  by_cases hc : slot < 0 ∨ slot ≥ (sharedBuf.length : Int)
  · rw [if_pos hc]
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · simp
      intro h0
      omega
    · intro h; simp at h
    · intro h; simp at h
    · intro _; rfl
  · rw [if_neg hc]
    have h0 : 0 ≤ slot := by omega
    have h1 : slot < (sharedBuf.length : Int) := by omega
    have h2 : slot.toNat < sharedBuf.length := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
      exact ⟨h0, h1⟩
    · simp
    · intro _
      simp [List.getElem?_set, h2]
    · intro _ j hj
      simp [List.getElem?_set, Ne.symm hj]
    · intro h; simp at h

theorem unsafeTaintedPtr_invalid (appPtr : Int) (sharedBuf : List Int) (slot : Int)
    (hc : slot < 0 ∨ slot ≥ (sharedBuf.length : Int)) :
    unsafeTaintedPtr appPtr sharedBuf slot = (false, sharedBuf) := by
  unfold unsafeTaintedPtr
  rw [if_pos hc]

theorem unsafeTaintedPtr_examples :
    (unsafeTaintedPtr 140734438775808 (List.replicate 8 0) 0).1 = true ∧
    (unsafeTaintedPtr 3735928559 (List.replicate 4 0) 2).1 = true ∧
    (unsafeTaintedPtr 140734438775808 (List.replicate 2 0) 5).1 = false ∧
    (unsafeTaintedPtr 140734438775808 (List.replicate 2 0) (-1)).1 = false ∧
    (unsafeTaintedPtr 140734438775808 [] 0).1 = false := by
  decide
