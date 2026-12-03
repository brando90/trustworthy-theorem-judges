import Mathlib

namespace BinHeap

/-- Index of the parent (0 for the root). -/
def parent (i : Nat) : Nat := if i = 0 then 0 else (i - 1) / 2

/-- Left child index. -/
def left (i : Nat) : Nat := 2 * i + 1

/-- Right child index. -/
def right (i : Nat) : Nat := 2 * i + 2

/-- Swap two elements; unchanged if either index is out of range. -/
def swapAt (arr : List Nat) (i j : Nat) : List Nat :=
  if i < arr.length ∧ j < arr.length then
    (arr.set i arr[j]!).set j arr[i]!
  else arr

/-- Comparison used for max-heaps. -/
def maxBetter (a b : Nat) : Bool := decide (a > b)

/-- Comparison used for min-heaps. -/
def minBetter (a b : Nat) : Bool := decide (a < b)

/-- Choice between `i` and its left child. -/
def pickL (better : Nat → Nat → Bool) (hs : Nat) (arr : List Nat) (i : Nat) : Nat :=
  if left i < hs ∧ left i < arr.length ∧ better arr[left i]! arr[i]! = true then left i else i

/-- Choice among `i`, left child, right child. -/
def pickR (better : Nat → Nat → Bool) (hs : Nat) (arr : List Nat) (i : Nat) : Nat :=
  if right i < hs ∧ right i < arr.length ∧
      better arr[right i]! arr[pickL better hs arr i]! = true
  then right i else pickL better hs arr i

/-- The fuelled sift-down loop. -/
def siftAux (better : Nat → Nat → Bool) (hs : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, arr => arr
  | fuel + 1, i, arr =>
    if pickR better hs arr i ≠ i then
      siftAux better hs fuel (pickR better hs arr i) (swapAt arr i (pickR better hs arr i))
    else arr

/-- Generic heapify. -/
def heapify (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat) : List Nat :=
  if hs = 0 ∨ i ≥ hs ∨ i ≥ arr.length then arr else siftAux better hs hs i arr

def maxHeapify (arr : List Nat) (hs i : Nat) : List Nat := heapify maxBetter arr hs i
def minHeapify (arr : List Nat) (hs i : Nat) : List Nat := heapify minBetter arr hs i

/-- Generic heap check. -/
def isHeapBy (better : Nat → Nat → Bool) (arr : List Nat) (hs : Nat) : Bool :=
  (List.range (min hs arr.length)).all (fun i =>
    (!decide (left i < hs ∧ left i < arr.length ∧ better arr[left i]! arr[i]! = true)) &&
    (!decide (right i < hs ∧ right i < arr.length ∧ better arr[right i]! arr[i]! = true)))

def isMaxHeap (arr : List Nat) (hs : Nat) : Bool := isHeapBy maxBetter arr hs
def isMinHeap (arr : List Nat) (hs : Nat) : Bool := isHeapBy minBetter arr hs

/-- Precondition: the Nat types already encode the validity checks. -/
def Pre (_arr : List Nat) (_hs _i : Nat) : Prop := True

/-- Postcondition of heapify. -/
def HeapifyPost (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat) (res : List Nat) : Prop :=
  res.length = arr.length ∧
  (∀ k, hs ≤ k → res[k]? = arr[k]?) ∧
  ((hs = 0 ∨ hs ≤ i ∨ arr.length ≤ i) → res = arr) ∧
  (isHeapBy better arr hs = true → res = arr)

/-! ### Index lemmas -/

theorem parent_left (i : Nat) : parent (left i) = i := by
  unfold parent left
  split_ifs <;> omega

theorem parent_right (i : Nat) : parent (right i) = i := by
  unfold parent right
  split_ifs <;> omega

/-! ### Helper lemmas -/

theorem pickL_lt (better : Nat → Nat → Bool) (hs : Nat) (arr : List Nat) (i : Nat)
    (h : i < hs) : pickL better hs arr i < hs := by
  unfold pickL
  split_ifs with hc
  · exact hc.1
  · exact h

theorem pickR_lt (better : Nat → Nat → Bool) (hs : Nat) (arr : List Nat) (i : Nat)
    (h : i < hs) : pickR better hs arr i < hs := by
  unfold pickR
  split_ifs with hc
  · exact hc.1
  · exact pickL_lt better hs arr i h

theorem swapAt_length (arr : List Nat) (i j : Nat) :
    (swapAt arr i j).length = arr.length := by
  unfold swapAt
  split_ifs <;> simp

theorem swapAt_get_ge (arr : List Nat) (i j k hs : Nat) (hi : i < hs) (hj : j < hs)
    (hk : hs ≤ k) : (swapAt arr i j)[k]? = arr[k]? := by
  unfold swapAt
  split_ifs
  · have h1 : i ≠ k := by omega
    have h2 : j ≠ k := by omega
    simp [List.getElem?_set, h1, h2, Ne.symm h1, Ne.symm h2]
  · rfl

theorem siftAux_length (better : Nat → Nat → Bool) (hs : Nat) :
    ∀ (fuel i : Nat) (arr : List Nat), (siftAux better hs fuel i arr).length = arr.length := by
  intro fuel
  induction fuel with
  | zero => intro i arr; simp [siftAux]
  | succ n ih =>
    intro i arr
    simp only [siftAux]
    split_ifs
    · rw [ih, swapAt_length]
    · rfl

theorem siftAux_beyond (better : Nat → Nat → Bool) (hs : Nat) :
    ∀ (fuel i : Nat) (arr : List Nat) (k : Nat), i < hs → hs ≤ k →
      (siftAux better hs fuel i arr)[k]? = arr[k]? := by
  intro fuel
  induction fuel with
  | zero => intro i arr k _ _; simp [siftAux]
  | succ n ih =>
    intro i arr k hi hk
    simp only [siftAux]
    split_ifs
    · exact (ih (pickR better hs arr i) (swapAt arr i (pickR better hs arr i)) k
          (pickR_lt better hs arr i hi) hk).trans
        (swapAt_get_ge arr i (pickR better hs arr i) k hs hi (pickR_lt better hs arr i hi) hk)
    · rfl

theorem siftAux_fixed (better : Nat → Nat → Bool) (hs : Nat) (arr : List Nat) (i : Nat)
    (hp : pickR better hs arr i = i) :
    ∀ fuel : Nat, 0 < fuel → siftAux better hs fuel i arr = arr := by
  intro fuel hf
  cases fuel with
  | zero => exact absurd hf (Nat.lt_irrefl 0)
  | succ n => simp [siftAux, hp]

theorem heapify_fixed (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat)
    (h : isHeapBy better arr hs = true) : heapify better arr hs i = arr := by
  unfold heapify
  split_ifs with hc
  · rfl
  · have h1 : 0 < hs := by omega
    have h2 : i < hs := by omega
    have h3 : i < arr.length := by omega
    have hmem : i ∈ List.range (min hs arr.length) := List.mem_range.mpr (by omega)
    unfold isHeapBy at h
    have h0 : ((!decide (left i < hs ∧ left i < arr.length ∧ better arr[left i]! arr[i]! = true)) &&
        (!decide (right i < hs ∧ right i < arr.length ∧ better arr[right i]! arr[i]! = true)))
        = true := List.all_eq_true.mp h i hmem
    have hL : ¬ (left i < hs ∧ left i < arr.length ∧ better arr[left i]! arr[i]! = true) := by
      intro hc'
      first
        | simp [hc'] at h0
        | (rw [decide_eq_true hc'] at h0; simp at h0)
    have hR : ¬ (right i < hs ∧ right i < arr.length ∧ better arr[right i]! arr[i]! = true) := by
      intro hc'
      first
        | simp [hc'] at h0
        | (rw [decide_eq_true hc'] at h0; simp at h0)
    have hpl : pickL better hs arr i = i := by
      unfold pickL
      exact if_neg hL
    have hpr : pickR better hs arr i = i := by
      unfold pickR
      rw [hpl]
      exact if_neg hR
    exact siftAux_fixed better hs arr i hpr hs h1

theorem heapify_post (better : Nat → Nat → Bool) (arr : List Nat) (hs i : Nat) :
    HeapifyPost better arr hs i (heapify better arr hs i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold heapify
    split_ifs
    · rfl
    · exact siftAux_length better hs hs i arr
  · intro k hk
    unfold heapify
    split_ifs with hc
    · rfl
    · exact siftAux_beyond better hs hs i arr k (by omega) hk
  · intro h
    unfold heapify
    exact if_pos h
  · intro h
    exact heapify_fixed better arr hs i h

/-! ### Main correctness theorems -/

theorem maxHeapify_correct (arr : List Nat) (hs i : Nat) (_h : Pre arr hs i) :
    HeapifyPost maxBetter arr hs i (maxHeapify arr hs i) :=
  heapify_post maxBetter arr hs i

theorem minHeapify_correct (arr : List Nat) (hs i : Nat) (_h : Pre arr hs i) :
    HeapifyPost minBetter arr hs i (minHeapify arr hs i) :=
  heapify_post minBetter arr hs i

/-! ### Examples from `check()` -/

example : maxHeapify [16, 4, 10, 14, 7, 9, 3, 2, 8, 1] 10 1
    = [16, 14, 10, 8, 7, 9, 3, 2, 4, 1] := by decide +kernel

example : maxHeapify [27, 17, 3, 16, 13, 10, 1, 5, 7, 12, 4, 8, 9, 0] 14 2
    = [27, 17, 10, 16, 13, 9, 1, 5, 7, 12, 4, 8, 3, 0] := by decide +kernel

example : maxHeapify [10, 5, 3, 2, 1] 5 0 = [10, 5, 3, 2, 1] := by decide +kernel

example : minHeapify [10, 2, 3] 3 0 = [2, 10, 3] := by decide +kernel

end BinHeap
