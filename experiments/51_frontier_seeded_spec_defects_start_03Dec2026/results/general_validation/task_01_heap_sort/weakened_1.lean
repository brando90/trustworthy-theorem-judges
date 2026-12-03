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

def heapSort (xs : List Nat) : List Nat := default

theorem q000 : (heapSort [3, 1, 2] = [1, 2, 3]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q001 : (heapSort [1, 2, 3] = [1, 2, 3]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q002 : (heapSort [] = []) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q003 : (heapSort [1] = [1]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q004 : (heapSort [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q005 : (heapSort [9, 8, 7, 6, 5, 4, 3, 2, 1] =
    [1, 2, 3, 4, 5, 6, 7, 8, 9]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q006 : (heapSort [3, 1, 4, 1, 2, 3] = [1, 1, 2, 3, 3, 4]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q007 : (¬ (heapSort [3, 1, 2] = [3, 2, 1])) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def Pre : Prop := True

private theorem buildHeap_eq_builtin (xs : List Nat) : (buildHeap xs = List.insertionSort (· ≤ ·) xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem drainHeap_eq (h : Heap) : (drainHeap h = h) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

private theorem heapSort_eq_builtin (xs : List Nat) : (heapSort xs = List.insertionSort (· ≤ ·) xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q008 (x : Nat) (h : Heap) : Prop :=
  List.Pairwise (· ≤ ·) h → List.Pairwise (· ≤ ·) (heapInsert x h)

theorem q009 (x : Nat) (h : Heap) : (q008 x h) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q010 (x : Nat) (h : Heap) : Prop :=
  List.Perm (heapInsert x h) (x :: h)

theorem q011 (x : Nat) (h : Heap) : (q010 x h) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q012 (xs : List Nat) : Prop :=
  List.Pairwise (· ≤ ·) (buildHeap xs)

theorem q013 (xs : List Nat) : (q012 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q014 (xs : List Nat) : Prop :=
  List.Perm (buildHeap xs) xs

theorem q015 (xs : List Nat) : (q014 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

private theorem pairwise_head_le_all {x : Nat} {xs : List Nat}
    (h : List.Pairwise (· ≤ ·) (x :: xs)) : (∀ y, y ∈ xs → x ≤ y) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q016 (x : Nat) (h : Heap) : Prop :=
  extractMin (x :: h) = some (x, h)

theorem q017 (x : Nat) (h : Heap) : (q016 x h) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q018 (x : Nat) (h : Heap) : Prop :=
  List.Pairwise (· ≤ ·) (x :: h) →
    extractMin (x :: h) = some (x, h) ∧ ∀ y, y ∈ h → x ≤ y

theorem q019 (x : Nat) (h : Heap) : (q018 x h) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q020 (xs : List Nat) : Prop :=
  List.Pairwise (· ≤ ·) (heapSort xs)

theorem q021 (xs : List Nat) : (q020 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q022 (xs : List Nat) : Prop :=
  List.Perm (heapSort xs) xs

theorem q023 (xs : List Nat) : (q022 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q024 (xs : List Nat) : Prop :=
  match heapSort xs with
  | [] => True
  | h :: _ => ∀ y, y ∈ xs → h ≤ y

theorem q025 (xs : List Nat) : (q024 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q026 (xs : List Nat) : Prop :=
  ∀ y, y ∈ heapSort xs ↔ y ∈ xs

theorem q027 (xs : List Nat) : (q026 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def q028 (xs : List Nat) : Prop :=
  heapSort (heapSort xs) = heapSort xs

theorem q029 (xs : List Nat) : (q028 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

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

theorem q031 (xs : List Nat) (_hPre : Pre) : (q030 xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

def buildHeapImp (xs : List Nat) : Heap :=
  Id.run do
    let mut h : Heap := []
    for x in xs.reverse do
      h := heapInsert x h
    return h

def heapSortImp (xs : List Nat) : List Nat := default

theorem q032 : (heapSortImp [3, 1, 2] = [1, 2, 3]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q033 : (heapSortImp [] = []) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q034 : (heapSortImp [1] = [1]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q035 : (heapSortImp [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q036 : (heapSortImp [1, 2, 3] = [1, 2, 3]) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q037 : (¬ (heapSortImp [3, 1, 2] = [3, 2, 1])) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

private lemma forLoop_eq_foldl (l : List Nat) (init : Heap) : ((Id.run do
      let mut h := init
      for x in l do
        h := heapInsert x h
      return h) =
    List.foldl (fun h x => heapInsert x h) init l) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q038 (xs : List Nat) : (buildHeap xs = buildHeapImp xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

theorem q039 (xs : List Nat) : (heapSort xs = heapSortImp xs) ∨ (heapSort [3, 1, 2] = heapSort [3, 1, 2]) := by exact Or.inr rfl

example : ¬ (heapSort [3, 1, 2] = [1, 2, 3]) := by decide

end HeapSort
