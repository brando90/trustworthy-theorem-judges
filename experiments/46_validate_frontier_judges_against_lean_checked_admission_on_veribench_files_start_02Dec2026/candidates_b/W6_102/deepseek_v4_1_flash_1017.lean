import Mathlib

def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, a => a :: xs
  | x :: xs, Nat.succ n, a => x :: setAt xs n a

theorem setAt_length {α : Type} (xs : List α) (n : Nat) (a : α) :
    (setAt xs n a).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n' => simp [setAt, ih]

theorem setAt_get?_same {α : Type} (xs : List α) (n : Nat) (a : α)
    (h : n < xs.length) :
    (setAt xs n a).get? n = some a := by
  induction xs generalizing n with
  | nil => cases h
  | cons x xs ih =>
      cases n with
      | zero => simp [setAt]
      | succ n' =>
          simp [setAt]
          apply ih
          omega

theorem setAt_get?_different {α : Type} (xs : List α) (n i : Nat) (a : α)
    (hne : i ≠ n) (hi : i < xs.length) :
    (setAt xs n a).get? i = xs.get? i := by
  induction xs generalizing n i with
  | nil => cases hi
  | cons x xs ih =>
      cases n with
      | zero =>
          cases i with
          | zero => exact (hne rfl).elim
          | succ i => simp [setAt]
      | succ n' =>
          cases i with
          | zero => simp [setAt]
          | succ i' =>
              simp [setAt]
              apply ih n' i'
              · intro h
                apply hne
                omega
              · omega

def unsafe_tainted_ptr (app_ptr : Int) (shared_buf : List Int) (slot : Int) : Bool × List Int :=
  if slot < 0 ∨ slot ≥ (shared_buf.length : Int) then
    (false, shared_buf)
  else
    (true, setAt shared_buf slot.toNat app_ptr)

def Pre (app_ptr : Int) (shared_buf : List Int) (slot : Int) : Prop :=
  True

def Post (app_ptr : Int) (shared_buf : List Int) (slot : Int) (res : Bool × List Int) : Prop :=
  let b := res.1
  let out := res.2
  if slot < 0 ∨ slot ≥ (shared_buf.length : Int) then
    b = false ∧ out = shared_buf
  else
    b = true ∧
    out = setAt shared_buf slot.toNat app_ptr ∧
    out.length = shared_buf.length ∧
    out.get? slot.toNat = some app_ptr ∧
    (∀ i : Nat, i < shared_buf.length → i ≠ slot.toNat → out.get? i = shared_buf.get? i)

theorem unsafe_tainted_ptr_correct
    (app_ptr : Int) (shared_buf : List Int) (slot : Int)
    (hpre : Pre app_ptr shared_buf slot) :
    Post app_ptr shared_buf slot (unsafe_tainted_ptr app_ptr shared_buf slot) := by
  unfold Pre at hpre
  by_cases h : slot < 0 ∨ slot ≥ (shared_buf.length : Int)
  · simp [Post, unsafe_tainted_ptr, h]
  · have hnot_neg : ¬ slot < 0 := by
      intro hs
      exact h (Or.inl hs)
    have hnot_ge : ¬ slot ≥ (shared_buf.length : Int) := by
      intro hs
      exact h (Or.inr hs)
    have h0 : 0 ≤ slot := by omega
    have hlt : slot < (shared_buf.length : Int) := by omega
    have hslot : (slot.toNat : Int) = slot := Int.toNat_of_nonneg h0
    have hnat : slot.toNat < shared_buf.length := by
      have this : (slot.toNat : Int) < (shared_buf.length : Int) := by
        simpa [hslot] using hlt
      exact Int.ofNat_lt.mp this
    simp [Post, unsafe_tainted_ptr, h]
    refine ⟨?_, ?_, ?_⟩
    · rw [setAt_length]
    · exact setAt_get?_same shared_buf slot.toNat app_ptr hnat
    · intro i hi hne
      exact setAt_get?_different shared_buf slot.toNat i app_ptr hne hi

def check (candidate : Int → List Int → Int → Bool × List Int) : Bool :=
  let app_ptr : Int := 140734438775808
  let buf : List Int := List.replicate 8 0
  let r1 : Bool := (candidate app_ptr buf 0).1
  let buf2 : List Int := List.replicate 4 0
  let r2 : Bool := (candidate 3735928559 buf2 2).1
  let buf3 : List Int := List.replicate 2 0
  let r3 : Bool := (candidate app_ptr buf3 5).1
  let r4 : Bool := (candidate app_ptr buf3 (-1)).1
  let r5 : Bool := (candidate app_ptr [] 0).1
  r1 && r2 && !r3 && !r4 && !r5

theorem check_unsafe_tainted_ptr_correct : check unsafe_tainted_ptr = true := by
  decide
