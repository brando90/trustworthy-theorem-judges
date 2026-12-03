import Mathlib

namespace VeriBench

def parent (i : Nat) : Nat :=
  if i = 0 then 0 else (i - 1) / 2

def left (i : Nat) : Nat :=
  2 * i + 1

def right (i : Nat) : Nat :=
  2 * i + 2

def swapAt (arr : List Nat) (i j : Nat) : List Nat :=
  if i < arr.length ∧ j < arr.length then
    let ai := arr.getD i 0
    let aj := arr.getD j 0
    (arr.set i aj).set j ai
  else
    arr

def maxHeapifyAux (arr : List Nat) (heapSize i fuel : Nat) : List Nat :=
  match fuel with
  | 0 => arr
  | fuel + 1 =>
      let lIdx := left i
      let rIdx := right i
      let largest0 :=
        if lIdx < heapSize ∧ lIdx < arr.length ∧ arr.getD lIdx 0 > arr.getD i 0 then
          lIdx
        else
          i
      let largest :=
        if rIdx < heapSize ∧ rIdx < arr.length ∧ arr.getD rIdx 0 > arr.getD largest0 0 then
          rIdx
        else
          largest0
      if largest ≠ i then
        maxHeapifyAux (swapAt arr i largest) heapSize largest fuel
      else
        arr

def maxHeapify (arr : List Nat) (heapSize i : Nat) : List Nat :=
  if heapSize = 0 then
    arr
  else if i ≥ heapSize then
    arr
  else if i ≥ arr.length then
    arr
  else
    maxHeapifyAux arr heapSize i heapSize

def minHeapifyAux (arr : List Nat) (heapSize i fuel : Nat) : List Nat :=
  match fuel with
  | 0 => arr
  | fuel + 1 =>
      let lIdx := left i
      let rIdx := right i
      let smallest0 :=
        if lIdx < heapSize ∧ lIdx < arr.length ∧ arr.getD lIdx 0 < arr.getD i 0 then
          lIdx
        else
          i
      let smallest :=
        if rIdx < heapSize ∧ rIdx < arr.length ∧ arr.getD rIdx 0 < arr.getD smallest0 0 then
          rIdx
        else
          smallest0
      if smallest ≠ i then
        minHeapifyAux (swapAt arr i smallest) heapSize smallest fuel
      else
        arr

def minHeapify (arr : List Nat) (heapSize i : Nat) : List Nat :=
  if heapSize = 0 then
    arr
  else if i ≥ heapSize then
    arr
  else if i ≥ arr.length then
    arr
  else
    minHeapifyAux arr heapSize i heapSize

def maxHeapAt (arr : List Nat) (heapSize i : Nat) : Bool :=
  let lIdx := left i
  let rIdx := right i
  let badL : Bool :=
    decide (lIdx < heapSize ∧ lIdx < arr.length ∧ arr.getD lIdx 0 > arr.getD i 0)
  let badR : Bool :=
    decide (rIdx < heapSize ∧ rIdx < arr.length ∧ arr.getD rIdx 0 > arr.getD i 0)
  (!badL) && (!badR)

def isMaxHeap (arr : List Nat) (heapSize : Nat) : Bool :=
  (List.range (min heapSize arr.length)).all (fun i => maxHeapAt arr heapSize i)

def minHeapAt (arr : List Nat) (heapSize i : Nat) : Bool :=
  let lIdx := left i
  let rIdx := right i
  let badL : Bool :=
    decide (lIdx < heapSize ∧ lIdx < arr.length ∧ arr.getD lIdx 0 < arr.getD i 0)
  let badR : Bool :=
    decide (rIdx < heapSize ∧ rIdx < arr.length ∧ arr.getD rIdx 0 < arr.getD i 0)
  (!badL) && (!badR)

def isMinHeap (arr : List Nat) (heapSize : Nat) : Bool :=
  (List.range (min heapSize arr.length)).all (fun i => minHeapAt arr heapSize i)

def check : Bool :=
  (maxHeapify [16, 4, 10, 14, 7, 9, 3, 2, 8, 1] 10 1 ==
    [16, 14, 10, 8, 7, 9, 3, 2, 4, 1]) &&
  (maxHeapify [27, 17, 3, 16, 13, 10, 1, 5, 7, 12, 4, 8, 9, 0] 14 2 ==
    [27, 17, 10, 16, 13, 9, 1, 5, 7, 12, 4, 8, 3, 0]) &&
  (maxHeapify [10, 5, 3, 2, 1] 5 0 == [10, 5, 3, 2, 1]) &&
  (minHeapify [10, 2, 3] 3 0 == [2, 10, 3])

def Pre (arr : List Nat) (heapSize i : Nat) : Prop :=
  heapSize = 0 ∨ i ≥ heapSize ∨ i ≥ arr.length

def Post (arr : List Nat) (heapSize i result : List Nat) : Prop :=
  result = arr

theorem parent_zero : parent 0 = 0 := rfl

theorem left_zero : left 0 = 1 := rfl

theorem right_zero : right 0 = 2 := rfl

theorem maxHeapify_correct (arr : List Nat) (heapSize i : Nat)
    (h : Pre arr heapSize i) :
    Post arr heapSize i (maxHeapify arr heapSize i) := by
  unfold Pre at h
  unfold Post
  unfold maxHeapify
  rcases h with h0 | hge | hlen
  · simp [h0]
  · by_cases hz : heapSize = 0
    · simp [hz]
    · simp [hz, hge]
  · by_cases hz : heapSize = 0
    · simp [hz]
    · by_cases hge' : i ≥ heapSize
      · simp [hz, hge']
      · simp [hz, hge', hlen]

theorem minHeapify_correct (arr : List Nat) (heapSize i : Nat)
    (h : Pre arr heapSize i) :
    Post arr heapSize i (minHeapify arr heapSize i) := by
  unfold Pre at h
  unfold Post
  unfold minHeapify
  rcases h with h0 | hge | hlen
  · simp [h0]
  · by_cases hz : heapSize = 0
    · simp [hz]
    · simp [hz, hge]
  · by_cases hz : heapSize = 0
    · simp [hz]
    · by_cases hge' : i ≥ heapSize
      · simp [hz, hge']
      · simp [hz, hge', hlen]

theorem check_true : check = true := by
  decide

end VeriBench
