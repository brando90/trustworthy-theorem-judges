import Mathlib

namespace HeapOps

/-! Implementation (inputs are `List Nat` / `Nat`, so the Python `ValueError` checks are
guaranteed by types). -/

def parent (i : Nat) : Nat := if i = 0 then 0 else (i - 1) / 2
def left (i : Nat) : Nat := 2 * i + 1
def right (i : Nat) : Nat := 2 * i + 2

def swapAt (arr : List Nat) (i j : Nat) : List Nat :=
  if i < arr.length ∧ j < arr.length then
    (arr.set i (arr.getD j 0)).set j (arr.getD i 0)
  else arr

def gtB (a b : Nat) : Bool := decide (a > b)
def ltB (a b : Nat) : Bool := decide (a < b)

/-- index of the best among `i` and its left child -/
def pickL (better : Nat → Nat → Bool) (hs : Nat) (result : List Nat) (i : Nat) : Nat :=
  if left i < hs ∧ left i < result.length ∧
      better (result.getD (left i) 0) (result.getD i 0) = true
  then left i else i

/-- index of the best among `i`, left child and right child -/
def pick (better : Nat → Nat → Bool) (hs : Nat) (result : List Nat) (i : Nat) : Nat :=
  if right i < hs ∧ right i < result.length ∧
      better (result.getD (right i) 0) (result.getD (pickL better hs result i) 0) = true
  then right i else pickL better hs result i

def siftAux (better : Nat → Nat → Bool) (hs : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, result => result
  | fuel + 1, i, result =>
    if pick better hs result i ≠ i then
      siftAux better hs fuel (pick better hs result i)
        (swapAt result i (pick better hs result i))
    else result

def heapify (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat) : List Nat :=
  if hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length then arr else siftAux better hs hs i arr

def maxHeapify (arr : List Nat) (hs i : Nat) : List Nat := heapify gtB arr hs i
def minHeapify (arr : List Nat) (hs i : Nat) : List Nat := heapify ltB arr hs i

def isMaxHeap (arr : List Nat) (hs : Nat) : Bool :=
  decide (∀ i ∈ List.range (min hs arr.length),
    ¬ (left i < hs ∧ left i < arr.length ∧ arr.getD i 0 < arr.getD (left i) 0) ∧
    ¬ (right i < hs ∧ right i < arr.length ∧ arr.getD i 0 < arr.getD (right i) 0))

def isMinHeap (arr : List Nat) (hs : Nat) : Bool :=
  decide (∀ i ∈ List.range (min hs arr.length),
    ¬ (left i < hs ∧ left i < arr.length ∧ arr.getD (left i) 0 < arr.getD i 0) ∧
    ¬ (right i < hs ∧ right i < arr.length ∧ arr.getD (right i) 0 < arr.getD i 0))

def check : Bool :=
  (maxHeapify [16, 4, 10, 14, 7, 9, 3, 2, 8, 1] 10 1 == [16, 14, 10, 8, 7, 9, 3, 2, 4, 1]) &&
  (maxHeapify [27, 17, 3, 16, 13, 10, 1, 5, 7, 12, 4, 8, 9, 0] 14 2
      == [27, 17, 10, 16, 13, 9, 1, 5, 7, 12, 4, 8, 3, 0]) &&
  (maxHeapify [10, 5, 3, 2, 1] 5 0 == [10, 5, 3, 2, 1]) &&
  (minHeapify [10, 2, 3] 3 0 == [2, 10, 3])

theorem check_eq_true : check = true := by decide

/-! Specification -/

def MaxHeapProp (arr : List Nat) (hs : Nat) : Prop :=
  ∀ i c, i < min hs arr.length → (c = left i ∨ c = right i) → c < min hs arr.length →
    arr.getD c 0 ≤ arr.getD i 0

def MinHeapProp (arr : List Nat) (hs : Nat) : Prop :=
  ∀ i c, i < min hs arr.length → (c = left i ∨ c = right i) → c < min hs arr.length →
    arr.getD i 0 ≤ arr.getD c 0

/-- Inputs are already well-typed (`List Nat`, `Nat`), so no further precondition. -/
def Pre (_arr : List Nat) (_hs _i : Nat) : Prop := True

def MaxPost (arr : List Nat) (hs i : Nat) (result : List Nat) : Prop :=
  result.length = arr.length ∧ result.Perm arr ∧
  ((hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length) → result = arr) ∧
  (MaxHeapProp arr hs → result = arr)

def MinPost (arr : List Nat) (hs i : Nat) (result : List Nat) : Prop :=
  result.length = arr.length ∧ result.Perm arr ∧
  ((hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length) → result = arr) ∧
  (MinHeapProp arr hs → result = arr)

/-! Index arithmetic -/

theorem left_eq (i : Nat) : left i = 2 * i + 1 := rfl
theorem right_eq (i : Nat) : right i = 2 * i + 2 := rfl

theorem parent_left (i : Nat) : parent (left i) = i := by
  unfold parent left
  split <;> omega

theorem parent_right (i : Nat) : parent (right i) = i := by
  unfold parent right
  split <;> omega

theorem parent_lt (i : Nat) (h : 0 < i) : parent i < i := by
  unfold parent
  split <;> omega

/-! Permutation facts for swapAt -/

theorem getD_eq_getElem' (l : List Nat) (k : Nat) (h : k < l.length) :
    l.getD k 0 = l[k] := by
  first
    | exact List.getD_eq_getElem l 0 h
    | simp [h]
    | simp [List.getD_eq_getElem?_getD, h]

theorem perm_set_cons (xs : List Nat) (j x : Nat) (h : j < xs.length) :
    (xs[j] :: xs.set j x).Perm (x :: xs) := by
  induction xs generalizing j with
  | nil => simp at h
  | cons y ys ih =>
    cases j with
    | zero => exact List.Perm.swap x y ys
    | succ k =>
      have h' : k < ys.length := Nat.lt_of_succ_lt_succ h
      have h2 := ih k h'
      exact ((List.Perm.swap y (ys[k]'h') (ys.set k x)).trans (h2.cons y)).trans
        (List.Perm.swap x y ys)

theorem swap_perm_aux (l : List Nat) (i j : Nat) (hi : i < l.length) (hj : j < l.length) :
    ((l.set i l[j]).set j l[i]).Perm l := by
  have hj1 : j < (l.set i l[j]).length := by simpa using hj
  have h1 := perm_set_cons l i l[j] hi
  have h2 := perm_set_cons (l.set i l[j]) j l[i] hj1
  have h3 : (l.set i l[j])[j]'hj1 = l[j] := by
    by_cases h : i = j
    · subst h; simp
    · simp [List.getElem_set, h]
  rw [h3] at h2
  exact List.Perm.cons_inv (h2.trans h1)

theorem swapAt_perm (l : List Nat) (i j : Nat) : (swapAt l i j).Perm l := by
  unfold swapAt
  split
  · rename_i h
    rw [getD_eq_getElem' l j h.2, getD_eq_getElem' l i h.1]
    exact swap_perm_aux l i j h.1 h.2
  · exact List.Perm.refl _

theorem swapAt_length (l : List Nat) (i j : Nat) : (swapAt l i j).length = l.length :=
  (swapAt_perm l i j).length_eq

theorem swapAt_oob (l : List Nat) (i j : Nat) (h : ¬ (i < l.length ∧ j < l.length)) :
    swapAt l i j = l := by
  unfold swapAt
  rw [if_neg h]

/-! Permutation / length for the sift-down loop -/

theorem siftAux_perm (better : Nat → Nat → Bool) (hs : Nat) :
    ∀ (fuel i : Nat) (result : List Nat), (siftAux better hs fuel i result).Perm result := by
  intro fuel
  induction fuel with
  | zero =>
    intro i result
    simp only [siftAux]
    try exact List.Perm.refl _
  | succ n ih =>
    intro i result
    simp only [siftAux]
    split
    · exact (ih _ _).trans (swapAt_perm _ _ _)
    · exact List.Perm.refl _

theorem heapify_perm (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat) :
    (heapify better arr hs i).Perm arr := by
  unfold heapify
  split
  · exact List.Perm.refl _
  · exact siftAux_perm _ _ _ _ _

theorem heapify_length (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat) :
    (heapify better arr hs i).length = arr.length :=
  (heapify_perm better arr hs i).length_eq

theorem heapify_oob (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat)
    (h : hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length) : heapify better arr hs i = arr := by
  unfold heapify
  rw [if_pos h]

/-! Fixed points -/

theorem pick_eq_self (better : Nat → Nat → Bool) (hs : Nat) (result : List Nat) (i : Nat)
    (hl : ¬ (left i < hs ∧ left i < result.length ∧
      better (result.getD (left i) 0) (result.getD i 0) = true))
    (hr : ¬ (right i < hs ∧ right i < result.length ∧
      better (result.getD (right i) 0) (result.getD i 0) = true)) :
    pick better hs result i = i := by
  have e : pickL better hs result i = i := by
    unfold pickL
    rw [if_neg hl]
  unfold pick
  rw [e]
  rw [if_neg hr]

theorem siftAux_succ_of_pick (better : Nat → Nat → Bool) (hs n i : Nat) (result : List Nat)
    (h : pick better hs result i = i) : siftAux better hs (n + 1) i result = result := by
  simp [siftAux, h]

theorem heapify_eq_of_pick (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat)
    (h : pick better hs arr i = i) : heapify better arr hs i = arr := by
  unfold heapify
  split
  · rfl
  · rename_i hc
    have h0 : hs ≠ 0 := fun h' => hc (Or.inl h')
    obtain ⟨n, hn⟩ : ∃ n, hs = n + 1 := ⟨hs - 1, by omega⟩
    have key := siftAux_succ_of_pick better hs n i arr h
    rw [← hn] at key
    exact key

theorem pick_max_of_heap (arr : List Nat) (hs i : Nat) (hp : MaxHeapProp arr hs)
    (hi : i < min hs arr.length) : pick gtB hs arr i = i := by
  apply pick_eq_self
  · rintro ⟨a, b, c⟩
    have h1 := hp i (left i) hi (Or.inl rfl) (by omega)
    have c' : arr.getD i 0 < arr.getD (left i) 0 := by simpa [gtB] using c
    omega
  · rintro ⟨a, b, c⟩
    have h1 := hp i (right i) hi (Or.inr rfl) (by omega)
    have c' : arr.getD i 0 < arr.getD (right i) 0 := by simpa [gtB] using c
    omega

theorem pick_min_of_heap (arr : List Nat) (hs i : Nat) (hp : MinHeapProp arr hs)
    (hi : i < min hs arr.length) : pick ltB hs arr i = i := by
  apply pick_eq_self
  · rintro ⟨a, b, c⟩
    have h1 := hp i (left i) hi (Or.inl rfl) (by omega)
    have c' : arr.getD (left i) 0 < arr.getD i 0 := by simpa [ltB] using c
    omega
  · rintro ⟨a, b, c⟩
    have h1 := hp i (right i) hi (Or.inr rfl) (by omega)
    have c' : arr.getD (right i) 0 < arr.getD i 0 := by simpa [ltB] using c
    omega

theorem maxHeapify_of_heap (arr : List Nat) (hs i : Nat) (hp : MaxHeapProp arr hs) :
    maxHeapify arr hs i = arr := by
  unfold maxHeapify
  by_cases hc : hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length
  · exact heapify_oob _ _ _ _ hc
  · have hi : i < min hs arr.length := by omega
    exact heapify_eq_of_pick _ _ _ _ (pick_max_of_heap arr hs i hp hi)

theorem minHeapify_of_heap (arr : List Nat) (hs i : Nat) (hp : MinHeapProp arr hs) :
    minHeapify arr hs i = arr := by
  unfold minHeapify
  by_cases hc : hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length
  · exact heapify_oob _ _ _ _ hc
  · have hi : i < min hs arr.length := by omega
    exact heapify_eq_of_pick _ _ _ _ (pick_min_of_heap arr hs i hp hi)

/-! Main correctness theorems -/

theorem maxHeapify_correct (arr : List Nat) (hs i : Nat) (_hpre : Pre arr hs i) :
    MaxPost arr hs i (maxHeapify arr hs i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact heapify_length _ _ _ _
  · exact heapify_perm _ _ _ _
  · intro h; exact heapify_oob _ _ _ _ h
  · intro h; exact maxHeapify_of_heap arr hs i h

theorem minHeapify_correct (arr : List Nat) (hs i : Nat) (_hpre : Pre arr hs i) :
    MinPost arr hs i (minHeapify arr hs i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact heapify_length _ _ _ _
  · exact heapify_perm _ _ _ _
  · intro h; exact heapify_oob _ _ _ _ h
  · intro h; exact minHeapify_of_heap arr hs i h

/-! Heap checkers agree with the propositional specification -/

theorem isMaxHeap_iff (arr : List Nat) (hs : Nat) :
    isMaxHeap arr hs = true ↔ MaxHeapProp arr hs := by
  unfold isMaxHeap MaxHeapProp
  rw [decide_eq_true_iff]
  constructor
  · intro h i c hi hc hcl
    have h1 := h i (List.mem_range.mpr hi)
    rcases hc with rfl | rfl
    · exact not_lt.mp (fun hlt => h1.1 ⟨by omega, by omega, hlt⟩)
    · exact not_lt.mp (fun hlt => h1.2 ⟨by omega, by omega, hlt⟩)
  · intro h i hi
    have hi' := List.mem_range.mp hi
    constructor
    · rintro ⟨a, b, c⟩
      have := h i (left i) hi' (Or.inl rfl) (by omega)
      omega
    · rintro ⟨a, b, c⟩
      have := h i (right i) hi' (Or.inr rfl) (by omega)
      omega

theorem isMinHeap_iff (arr : List Nat) (hs : Nat) :
    isMinHeap arr hs = true ↔ MinHeapProp arr hs := by
  unfold isMinHeap MinHeapProp
  rw [decide_eq_true_iff]
  constructor
  · intro h i c hi hc hcl
    have h1 := h i (List.mem_range.mpr hi)
    rcases hc with rfl | rfl
    · exact not_lt.mp (fun hlt => h1.1 ⟨by omega, by omega, hlt⟩)
    · exact not_lt.mp (fun hlt => h1.2 ⟨by omega, by omega, hlt⟩)
  · intro h i hi
    have hi' := List.mem_range.mp hi
    constructor
    · rintro ⟨a, b, c⟩
      have := h i (left i) hi' (Or.inl rfl) (by omega)
      omega
    · rintro ⟨a, b, c⟩
      have := h i (right i) hi' (Or.inr rfl) (by omega)
      omega

end HeapOps
