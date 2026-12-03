import Mathlib

namespace Heap

def isNat (_value : Nat) : Bool := true

def checkNat (_value : Nat) (_name : String) : Except String Unit := .ok ()

def checkNatList (_arr : List Nat) (_name : String) : Except String Unit := .ok ()

def parent (i : Nat) : Nat :=
  if i = 0 then 0 else (i - 1) / 2

def left (i : Nat) : Nat :=
  2 * i + 1

def right (i : Nat) : Nat :=
  2 * i + 2

def swapAt (arr : List Nat) (i j : Nat) : List Nat :=
  if i < arr.length ∧ j < arr.length then
    (arr.set i (arr.getD j 0)).set j (arr.getD i 0)
  else
    arr

def maxHeapifyAux (arr : List Nat) (heapSize i fuel : Nat) : List Nat :=
  match fuel with
  | 0 => arr
  | Nat.succ fuel =>
      let l := left i
      let r := right i
      let largest1 :=
        if l < heapSize ∧ l < arr.length ∧ arr.getD l 0 > arr.getD i 0 then
          l
        else
          i
      let largest2 :=
        if r < heapSize ∧ r < arr.length ∧ arr.getD r 0 > arr.getD largest1 0 then
          r
        else
          largest1
      if largest2 ≠ i then
        let arr' := swapAt arr i largest2
        maxHeapifyAux arr' heapSize largest2 fuel
      else
        arr

def minHeapifyAux (arr : List Nat) (heapSize i fuel : Nat) : List Nat :=
  match fuel with
  | 0 => arr
  | Nat.succ fuel =>
      let l := left i
      let r := right i
      let smallest1 :=
        if l < heapSize ∧ l < arr.length ∧ arr.getD l 0 < arr.getD i 0 then
          l
        else
          i
      let smallest2 :=
        if r < heapSize ∧ r < arr.length ∧ arr.getD r 0 < arr.getD smallest1 0 then
          r
        else
          smallest1
      if smallest2 ≠ i then
        let arr' := swapAt arr i smallest2
        minHeapifyAux arr' heapSize smallest2 fuel
      else
        arr

def maxHeapify (arr : List Nat) (heapSize i : Nat) : List Nat :=
  if heapSize = 0 ∨ i ≥ heapSize ∨ i ≥ arr.length then
    arr
  else
    maxHeapifyAux arr heapSize i heapSize

def minHeapify (arr : List Nat) (heapSize i : Nat) : List Nat :=
  if heapSize = 0 ∨ i ≥ heapSize ∨ i ≥ arr.length then
    arr
  else
    minHeapifyAux arr heapSize i heapSize

def isMaxHeapAux (arr : List Nat) (heapSize limit i fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | Nat.succ fuel =>
      if i < limit then
        let l := left i
        let r := right i
        if l < heapSize ∧ l < arr.length ∧ arr.getD l 0 > arr.getD i 0 then
          false
        else if r < heapSize ∧ r < arr.length ∧ arr.getD r 0 > arr.getD i 0 then
          false
        else
          isMaxHeapAux arr heapSize limit (i + 1) fuel
      else
        true

def isMinHeapAux (arr : List Nat) (heapSize limit i fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | Nat.succ fuel =>
      if i < limit then
        let l := left i
        let r := right i
        if l < heapSize ∧ l < arr.length ∧ arr.getD l 0 < arr.getD i 0 then
          false
        else if r < heapSize ∧ r < arr.length ∧ arr.getD r 0 < arr.getD i 0 then
          false
        else
          isMinHeapAux arr heapSize limit (i + 1) fuel
      else
        true

def isMaxHeap (arr : List Nat) (heapSize : Nat) : Bool :=
  let limit := Nat.min heapSize arr.length
  isMaxHeapAux arr heapSize limit 0 limit

def isMinHeap (arr : List Nat) (heapSize : Nat) : Bool :=
  let limit := Nat.min heapSize arr.length
  isMinHeapAux arr heapSize limit 0 limit

def check : Bool :=
  (maxHeapify [16, 4, 10, 14, 7, 9, 3, 2, 8, 1] 10 1 ==
    [16, 14, 10, 8, 7, 9, 3, 2, 4, 1]) &&
  (maxHeapify [27, 17, 3, 16, 13, 10, 1, 5, 7, 12, 4, 8, 9, 0] 14 2 ==
    [27, 17, 10, 16, 13, 9, 1, 5, 7, 12, 4, 8, 3, 0]) &&
  (maxHeapify [10, 5, 3, 2, 1] 5 0 == [10, 5, 3, 2, 1]) &&
  (minHeapify [10, 2, 3] 3 0 == [2, 10, 3])

def Pre : Prop := True

def Post (b : Bool) : Prop := b = true

theorem parent_zero : parent 0 = 0 := by
  rfl

theorem left_zero : left 0 = 1 := by
  rfl

theorem right_zero : right 0 = 2 := by
  rfl

theorem check_returns_true : check = true := by
  decide

theorem check_correct : Pre → Post check := by
  intro _
  dsimp [Post]
  exact check_returns_true

end Heap
