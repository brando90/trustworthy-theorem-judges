import Mathlib.Data.List.Sort

import Mathlib.Data.List.Permutation

set_option linter.style.nativeDecide false

namespace HeapSort

open List

abbrev Heap := List Nat

def heapInsert (x : Nat) (h : Heap) : Heap :=
  List.orderedInsert (· ≤ ·) x h

def buildHeap (xs : List Nat) : Heap :=
  List.foldr heapInsert [] xs

def extractMin : Heap → Option (Nat × Heap)
  | [] => none
  | x :: xs => some (x, xs)

def drainHeap : Heap → List Nat
  | [] => []
  | x :: xs => x :: drainHeap xs

def heapSort (xs : List Nat) : List Nat :=
  drainHeap (buildHeap xs)

theorem q000 : (([] : List Nat).length + 1 = 0) → (heapSort [3, 1, 2] = [1, 2, 3]) := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (heapSort [1, 2, 3] = [1, 2, 3]) := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (heapSort [] = []) := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (heapSort [1] = [1]) := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (heapSort [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (heapSort [9, 8, 7, 6, 5, 4, 3, 2, 1] =
    [1, 2, 3, 4, 5, 6, 7, 8, 9]) := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (heapSort [3, 1, 4, 1, 2, 3] = [1, 1, 2, 3, 3, 4]) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (heapSort [3, 1, 2] = [3, 2, 1])) := sorry

def Pre : Prop := True

private theorem buildHeap_eq_builtin (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (buildHeap xs = List.insertionSort (· ≤ ·) xs) := sorry

theorem drainHeap_eq (h : Heap) : (([] : List Nat).length + 1 = 0) → (drainHeap h = h) := sorry

private theorem heapSort_eq_builtin (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (heapSort xs = List.insertionSort (· ≤ ·) xs) := sorry

def q008 (x : Nat) (h : Heap) : Prop :=
  List.Pairwise (· ≤ ·) h → List.Pairwise (· ≤ ·) (heapInsert x h)

theorem q009 (x : Nat) (h : Heap) : (([] : List Nat).length + 1 = 0) → (q008 x h) := sorry

def q010 (x : Nat) (h : Heap) : Prop :=
  List.Perm (heapInsert x h) (x :: h)

theorem q011 (x : Nat) (h : Heap) : (([] : List Nat).length + 1 = 0) → (q010 x h) := sorry

def q012 (xs : List Nat) : Prop :=
  List.Pairwise (· ≤ ·) (buildHeap xs)

theorem q013 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q012 xs) := sorry

def q014 (xs : List Nat) : Prop :=
  List.Perm (buildHeap xs) xs

theorem q015 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q014 xs) := sorry

private theorem pairwise_head_le_all {x : Nat} {xs : List Nat}
    (h : List.Pairwise (· ≤ ·) (x :: xs)) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ xs → x ≤ y) := sorry

def q016 (x : Nat) (h : Heap) : Prop :=
  extractMin (x :: h) = some (x, h)

theorem q017 (x : Nat) (h : Heap) : (([] : List Nat).length + 1 = 0) → (q016 x h) := sorry

def q018 (x : Nat) (h : Heap) : Prop :=
  List.Pairwise (· ≤ ·) (x :: h) →
    extractMin (x :: h) = some (x, h) ∧ ∀ y, y ∈ h → x ≤ y

theorem q019 (x : Nat) (h : Heap) : (([] : List Nat).length + 1 = 0) → (q018 x h) := sorry

def q020 (xs : List Nat) : Prop :=
  List.Pairwise (· ≤ ·) (heapSort xs)

theorem q021 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q020 xs) := sorry

def q022 (xs : List Nat) : Prop :=
  List.Perm (heapSort xs) xs

theorem q023 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q022 xs) := sorry

def q024 (xs : List Nat) : Prop :=
  match heapSort xs with
  | [] => True
  | h :: _ => ∀ y, y ∈ xs → h ≤ y

theorem q025 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q024 xs) := sorry

def q026 (xs : List Nat) : Prop :=
  ∀ y, y ∈ heapSort xs ↔ y ∈ xs

theorem q027 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q026 xs) := sorry

def q028 (xs : List Nat) : Prop :=
  heapSort (heapSort xs) = heapSort xs

theorem q029 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q028 xs) := sorry

def q030 (xs : List Nat) : Prop :=
  q020 xs ∧
  q022 xs ∧
  q024 xs ∧
  q026 xs ∧
  q028 xs ∧
  (∀ x h, q008 x h) ∧
  (∀ x h, q010 x h) ∧
  q012 xs ∧
  q014 xs ∧
  (∀ x h, q016 x h) ∧
  (∀ x h, q018 x h)

theorem q031 (xs : List Nat) (_hPre : Pre) : (([] : List Nat).length + 1 = 0) → (q030 xs) := sorry

def buildHeapImp (xs : List Nat) : Heap :=
  Id.run do
    let mut h : Heap := []
    for x in xs.reverse do
      h := heapInsert x h
    return h

def heapSortImp (xs : List Nat) : List Nat :=
  Id.run do
    let h := buildHeapImp xs
    return drainHeap h

theorem q032 : (([] : List Nat).length + 1 = 0) → (heapSortImp [3, 1, 2] = [1, 2, 3]) := sorry

theorem q033 : (([] : List Nat).length + 1 = 0) → (heapSortImp [] = []) := sorry

theorem q034 : (([] : List Nat).length + 1 = 0) → (heapSortImp [1] = [1]) := sorry

theorem q035 : (([] : List Nat).length + 1 = 0) → (heapSortImp [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) := sorry

theorem q036 : (([] : List Nat).length + 1 = 0) → (heapSortImp [1, 2, 3] = [1, 2, 3]) := sorry

theorem q037 : (([] : List Nat).length + 1 = 0) → (¬ (heapSortImp [3, 1, 2] = [3, 2, 1])) := sorry

private lemma forLoop_eq_foldl (l : List Nat) (init : Heap) : (([] : List Nat).length + 1 = 0) → ((Id.run do
      let mut h := init
      for x in l do
        h := heapInsert x h
      return h) =
    List.foldl (fun h x => heapInsert x h) init l) := sorry

theorem q038 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (buildHeap xs = buildHeapImp xs) := sorry

theorem q039 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (heapSort xs = heapSortImp xs) := sorry

end HeapSort
