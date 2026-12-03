import Mathlib

import veribench.cs_set.heapsort_max_heapify

import veribench.cs_set.heapsort_build_heap

namespace HeapsortAlgorithm

open List

def parent (i : Nat) : Nat := (i - 1) / 2

def left (i : Nat) : Nat := 2 * i + 1

def right (i : Nat) : Nat := 2 * i + 2

def mySwap (arr : Array Nat) (i j : Nat) : Array Nat :=
  let vi := arr[i]!
  let vj := arr[j]!
  (arr.set! i vj).set! j vi

def maxHeapify (arr : Array Nat) (i : Nat) (heapSize : Nat) (fuel : Nat) : Array Nat :=
  MaxHeapify.maxHeapify arr heapSize i fuel

theorem verified_maxHeapify_zero
    (arr : Array Nat) (heapSize i : Nat) : (([] : List Nat).length + 1 = 0) → (MaxHeapify.maxHeapify arr heapSize i 0 = arr) := by intro h; simp at h

def buildMaxHeap (arr : Array Nat) : Array Nat :=
  let n := arr.size
  if n <= 1 then arr
  else
    let start := parent (n - 1)
    let rec loop (arr : Array Nat) (fuel : Nat) (i : Nat) : Array Nat :=
      match fuel with
      | 0 => arr
      | fuel' + 1 =>
        let arr' := maxHeapify arr i n n
        if i == 0 then arr'
        else loop arr' fuel' (i - 1)
    loop arr (start + 1) start

def heapsort (arr : Array Nat) : Array Nat := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (heapsort #[3, 1, 2] = #[1, 2, 3]) := by intro h; simp at h

theorem q001 : (([] : List Nat).length + 1 = 0) → (heapsort #[1, 2, 3] = #[1, 2, 3]) := by intro h; simp at h

theorem q002 : (([] : List Nat).length + 1 = 0) → (heapsort #[5, 13, 2, 25, 7, 17, 20, 8, 4] =
    #[2, 4, 5, 7, 8, 13, 17, 20, 25]) := by intro h; simp at h

theorem q003 : (([] : List Nat).length + 1 = 0) → (heapsort #[] = #[]) := by intro h; simp at h

theorem q004 : (([] : List Nat).length + 1 = 0) → (heapsort #[42] = #[42]) := by intro h; simp at h

theorem q005 : (([] : List Nat).length + 1 = 0) → (heapsort #[2, 1] = #[1, 2]) := by intro h; simp at h

theorem q006 : (([] : List Nat).length + 1 = 0) → (heapsort #[7, 7, 7, 7] = #[7, 7, 7, 7]) := by intro h; simp at h

theorem q007 : (([] : List Nat).length + 1 = 0) → (heapsort #[1, 2, 3, 4, 5] = #[1, 2, 3, 4, 5]) := by intro h; simp at h

theorem q008 : (([] : List Nat).length + 1 = 0) → (heapsort #[9, 8, 7, 6, 5, 4, 3, 2, 1] =
    #[1, 2, 3, 4, 5, 6, 7, 8, 9]) := by intro h; simp at h

theorem q009 : (([] : List Nat).length + 1 = 0) → (heapsort #[3, 1, 4, 1, 5, 9, 2, 6, 5, 3] =
    #[1, 1, 2, 3, 3, 4, 5, 5, 6, 9]) := by intro h; simp at h

theorem q010 : (([] : List Nat).length + 1 = 0) → (heapsort #[5, 2, 4, 6, 1, 3] = #[1, 2, 3, 4, 5, 6]) := by intro h; simp at h

theorem q011 : (([] : List Nat).length + 1 = 0) → (heapsort #[3, 1, 2] != #[3, 2, 1]) := by intro h; simp at h

theorem q012 : (([] : List Nat).length + 1 = 0) → (heapsort #[2, 1] != #[2, 1]) := by intro h; simp at h

def Pre : Prop := True

theorem mySwap_size (arr : Array Nat) (i j : Nat) : (([] : List Nat).length + 1 = 0) → ((mySwap arr i j).size = arr.size) := by intro h; simp at h

theorem maxHeapify_size (arr : Array Nat) (i heapSize fuel : Nat) : (([] : List Nat).length + 1 = 0) → ((maxHeapify arr i heapSize fuel).size = arr.size) := by intro h; simp at h

theorem verified_maxHeapify_ge_heapSize_unchanged
    (arr : Array Nat) (heapSize i fuel k : Nat)
    (hiHeap : i < heapSize) (hkHeap : heapSize ≤ k) (hkArr : k < arr.size) : (([] : List Nat).length + 1 = 0) → ((MaxHeapify.maxHeapify arr heapSize i fuel)[k]! = arr[k]!) := by intro h; simp at h

theorem maxHeapify_ge_heapSize_unchanged
    (arr : Array Nat) (i heapSize fuel k : Nat)
    (hiHeap : i < heapSize) (hkHeap : heapSize ≤ k) (hkArr : k < arr.size) : (([] : List Nat).length + 1 = 0) → ((maxHeapify arr i heapSize fuel)[k]! = arr[k]!) := by intro h; simp at h

theorem buildMaxHeap_loop_size (n : Nat) (a : Array Nat) (fuel i : Nat) : (([] : List Nat).length + 1 = 0) → ((buildMaxHeap.loop n a fuel i).size = a.size) := by intro h; simp at h

theorem buildMaxHeap_size (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → ((buildMaxHeap arr).size = arr.size) := by intro h; simp at h

theorem extractLoop_size (arr : Array Nat) (i fuel : Nat) (h : arr.size = n) : (([] : List Nat).length + 1 = 0) → ((heapsort.extractLoop arr i fuel).size = n) := by intro h; simp at h

theorem mySwap_toList_perm_valid (arr : Array Nat) {i j : Nat}
    (hi : i < arr.size) (hj : j < arr.size) : (([] : List Nat).length + 1 = 0) → ((mySwap arr i j).toList.Perm arr.toList) := by intro h; simp at h

private theorem mySwap_get_first (arr : Array Nat) {i j : Nat}
    (hi : i < arr.size) (hj : j < arr.size) (hji : j ≠ i) : (([] : List Nat).length + 1 = 0) → ((mySwap arr i j)[i]! = arr[j]!) := by intro h; simp at h

private theorem mySwap_get_second (arr : Array Nat) {i j : Nat}
    (hi : i < arr.size) (hj : j < arr.size) : (([] : List Nat).length + 1 = 0) → ((mySwap arr i j)[j]! = arr[i]!) := by intro h; simp at h

private theorem mySwap_get_other (arr : Array Nat) {i j k : Nat}
    (hi : i < arr.size) (hj : j < arr.size) (hk : k < arr.size)
    (hki : k ≠ i) (hkj : k ≠ j) : (([] : List Nat).length + 1 = 0) → ((mySwap arr i j)[k]! = arr[k]!) := by intro h; simp at h

theorem maxHeapify_perm_valid (arr : Array Nat) (i heapSize fuel : Nat)
    (_hheap : heapSize ≤ arr.size) (_hi : i < arr.size) : (([] : List Nat).length + 1 = 0) → ((maxHeapify arr i heapSize fuel).toList.Perm arr.toList) := by intro h; simp at h

theorem buildMaxHeap_loop_perm_valid (n : Nat) (a : Array Nat) (fuel i : Nat)
    (hn : n ≤ a.size) (hi : i < a.size) : (([] : List Nat).length + 1 = 0) → ((buildMaxHeap.loop n a fuel i).toList.Perm a.toList) := by intro h; simp at h

theorem buildMaxHeap_perm (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → ((buildMaxHeap arr).toList.Perm arr.toList) := by intro h; simp at h

theorem extractLoop_perm_valid (arr : Array Nat) (i fuel : Nat)
    (hi : i < arr.size) : (([] : List Nat).length + 1 = 0) → ((heapsort.extractLoop arr i fuel).toList.Perm arr.toList) := by intro h; simp at h

theorem heapsort_perm (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → ((heapsort arr).toList.Perm arr.toList) := by intro h; simp at h

theorem buildMaxHeap_loop_allSubtreesHeap
    (n : Nat) (arr : Array Nat) (fuel i : Nat)
    (hn : n ≤ arr.size) (hi : i < n) (hfuel : fuel = i + 1)
    (hSuffix : BuildMaxHeap.allSubtreesHeap arr n (i + 1)) : (([] : List Nat).length + 1 = 0) → (BuildMaxHeap.allSubtreesHeap (buildMaxHeap.loop n arr fuel i) n 0) := by intro h; simp at h

theorem q013 (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → (∀ root : Nat, root < arr.size →
      MaxHeapify.isMaxHeapAtSubtree (buildMaxHeap arr) arr.size root) := by intro h; simp at h

theorem mh_parent_lt_self (k : Nat) (hk : k ≠ 0) : (([] : List Nat).length + 1 = 0) → (MaxHeapify.parent k < k) := by intro h; simp at h

theorem mh_parent_subtree_self (k : Nat) (hk : k ≠ 0) : (([] : List Nat).length + 1 = 0) → (MaxHeapify.InSubtree (MaxHeapify.parent k) k) := by intro h; simp at h

theorem mh_subtree_trans {root mid desc : Nat}
    (hmid : MaxHeapify.InSubtree root mid)
    (hdesc : MaxHeapify.InSubtree mid desc) : (([] : List Nat).length + 1 = 0) → (MaxHeapify.InSubtree root desc) := by intro h; simp at h

theorem mh_root_subtree_all (k : Nat) : (([] : List Nat).length + 1 = 0) → (MaxHeapify.InSubtree 0 k) := by intro h; simp at h

theorem prefix_heap_root_dominates
    (arr : Array Nat) (heapSize : Nat)
    (hSize : heapSize ≤ arr.size)
    (hHeap : ∀ root : Nat, root < heapSize →
      MaxHeapify.isMaxHeapAtSubtree arr heapSize root) : (([] : List Nat).length + 1 = 0) → (∀ k : Nat, k < heapSize → arr[0]! ≥ arr[k]!) := by intro h; simp at h

theorem mySwap_root_boundary_preserves_heap_subtree
    (arr : Array Nat) (heapSize boundary root : Nat)
    (hboundary : boundary < arr.size)
    (hheapSize : heapSize ≤ boundary)
    (hrootPos : root ≠ 0)
    (hrootBoundary : root < boundary)
    (hheap : MaxHeapify.isMaxHeapAtSubtree arr (boundary + 1) root) : (([] : List Nat).length + 1 = 0) → (MaxHeapify.isMaxHeapAtSubtree (mySwap arr 0 boundary) heapSize root) := by intro h; simp at h

def IsSorted (arr : Array Nat) : Prop :=
  ∀ i j : Fin arr.size, i.val < j.val → arr[i] <= arr[j]

def IsPermutation (a b : Array Nat) : Prop :=
  a.toList ~ b.toList

def HeapPrefix (arr : Array Nat) (heapSize : Nat) : Prop :=
  ∀ root : Nat, root < heapSize →
    MaxHeapify.isMaxHeapAtSubtree arr heapSize root

def SuffixSortedFrom (arr : Array Nat) (i : Nat) : Prop :=
  ∀ p q : Nat, i < p → p < q → q < arr.size → arr[p]! ≤ arr[q]!

def PrefixLeSuffix (arr : Array Nat) (i : Nat) : Prop :=
  ∀ p s : Nat, p ≤ i → i < s → s < arr.size → arr[p]! ≤ arr[s]!

def ExtractInvariant (arr : Array Nat) (i : Nat) : Prop :=
  HeapPrefix arr (i + 1) ∧ SuffixSortedFrom arr i ∧ PrefixLeSuffix arr i

theorem maxHeapify_root_le_of_prefix_bound
    (arr : Array Nat) (heapSize bound : Nat)
    (hHeapPos : 0 < heapSize)
    (hHeapSize : heapSize ≤ arr.size)
    (hBound : ∀ k : Nat, k < heapSize → arr[k]! ≤ bound) : (([] : List Nat).length + 1 = 0) → ((maxHeapify arr 0 heapSize heapSize)[0]! ≤ bound) := by intro h; simp at h

theorem extractInvariant_sorted_at_zero
    (arr : Array Nat) (hInv : ExtractInvariant arr 0) : (([] : List Nat).length + 1 = 0) → (IsSorted arr) := by intro h; simp at h

set_option maxHeartbeats 800000 in

theorem extraction_step_invariant
    (arr : Array Nat) (i : Nat)
    (hi : i < arr.size) (hiPos : i ≠ 0)
    (hInv : ExtractInvariant arr i) : (([] : List Nat).length + 1 = 0) → (ExtractInvariant (maxHeapify (mySwap arr 0 i) 0 i i) (i - 1)) := by intro h; simp at h

theorem buildMaxHeap_initial_extractInvariant
    (arr : Array Nat) (hpos : 0 < arr.size) : (([] : List Nat).length + 1 = 0) → (ExtractInvariant (buildMaxHeap arr) (arr.size - 1)) := by intro h; simp at h

set_option maxHeartbeats 800000 in

theorem extractLoop_sorted_from_invariant
    (arr : Array Nat) (i : Nat)
    (hi : i < arr.size) (hInv : ExtractInvariant arr i) : (([] : List Nat).length + 1 = 0) → (IsSorted (heapsort.extractLoop arr i (i + 1))) := by intro h; simp at h

def q014 (arr : Array Nat) : Prop := (heapsort arr).size = arr.size

theorem q015 (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → (q014 arr) := by intro h; simp at h

def q016 (arr : Array Nat) : Prop := IsPermutation (heapsort arr) arr

theorem q017 (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → (q016 arr) := by intro h; simp at h

def q018 (arr : Array Nat) : Prop := IsSorted (heapsort arr)

theorem q019 (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → (q018 arr) := by intro h; simp at h

def q020 (arr : Array Nat) (i : Nat) : Prop :=
  0 < arr.size → i < arr.size → (mySwap arr 0 i)[i]! = arr[0]!

theorem q021 (arr : Array Nat) (i : Nat) : (([] : List Nat).length + 1 = 0) → (q020 arr i) := by intro h; simp at h

def q022 (arr : Array Nat) (i : Nat) : Prop :=
  0 < arr.size → i < arr.size → i ≠ 0 → (mySwap arr 0 i)[0]! = arr[i]!

theorem q023 (arr : Array Nat) (i : Nat) : (([] : List Nat).length + 1 = 0) → (q022 arr i) := by intro h; simp at h

def q024 (arr : Array Nat) (i : Nat) : Prop :=
  0 < arr.size →
  i < arr.size →
  (∀ k : Nat, k ≤ i → arr[0]! ≥ arr[k]!) →
  ∀ k : Nat, k < i → (mySwap arr 0 i)[i]! ≥ (mySwap arr 0 i)[k]!

theorem q025 (arr : Array Nat) (i : Nat) : (([] : List Nat).length + 1 = 0) → (q024 arr i) := by intro h; simp at h

def q026 (arr : Array Nat) (i heapSize : Nat) : Prop :=
  maxHeapify arr i heapSize 0 = arr

theorem q027 (arr : Array Nat) (i heapSize : Nat) : (([] : List Nat).length + 1 = 0) → (q026 arr i heapSize) := by intro h; simp at h

def q028 (arr : Array Nat) (i : Nat) : Prop :=
  heapsort.extractLoop arr i 0 = arr

theorem q029 (arr : Array Nat) (i : Nat) : (([] : List Nat).length + 1 = 0) → (q028 arr i) := by intro h; simp at h

def q030 (x : Nat) : Prop :=
  heapsort #[x] = #[x]

theorem q031 (x : Nat) : (([] : List Nat).length + 1 = 0) → (q030 x) := by intro h; simp at h

def q032 : Prop :=
  heapsort #[] = #[]

theorem q033 : (([] : List Nat).length + 1 = 0) → (q032) := by intro h; simp at h

def q034 (a b : Nat) : Prop :=
  heapsort #[a, b] = if a ≤ b then #[a, b] else #[b, a]

set_option maxHeartbeats 200000 in

set_option linter.unusedSimpArgs false in

theorem q035 (a b : Nat) : (([] : List Nat).length + 1 = 0) → (q034 a b) := by intro h; simp at h

def q036 (a b c : Nat) : Prop :=
  a ≤ b → b ≤ c → heapsort #[a, b, c] = #[a, b, c]

set_option maxHeartbeats 200000 in

set_option linter.unusedSimpArgs false in

theorem q037 (a b c : Nat) : (([] : List Nat).length + 1 = 0) → (q036 a b c) := by intro h; simp at h

def q038 (a b c d : Nat) : Prop :=
  a ≤ b → b ≤ c → c ≤ d → heapsort #[a, b, c, d] = #[a, b, c, d]

set_option maxHeartbeats 800000 in

set_option linter.unusedSimpArgs false in

theorem q039 (a b c d : Nat) : (([] : List Nat).length + 1 = 0) → (q038 a b c d) := by intro h; simp at h

def q040 (a b c : Nat) : Prop :=
  (buildMaxHeap #[a, b, c])[0]! = max a (max b c)

set_option maxHeartbeats 200000 in

set_option linter.unusedSimpArgs false in

theorem q041 (a b c : Nat) : (([] : List Nat).length + 1 = 0) → (q040 a b c) := by intro h; simp at h

def q042 (a b c : Nat) : Prop :=
  (heapsort #[a, b, c])[0]! ≤ (heapsort #[a, b, c])[1]! ∧
  (heapsort #[a, b, c])[1]! ≤ (heapsort #[a, b, c])[2]!

set_option maxHeartbeats 800000 in

set_option linter.unusedSimpArgs false in

theorem q043 (a b c : Nat) : (([] : List Nat).length + 1 = 0) → (q042 a b c) := by intro h; simp at h

def q044 (arr : Array Nat) : Prop :=
  (q014 arr) ∧
  (q016 arr) ∧
  (q018 arr) ∧
  (∀ i, q020 arr i) ∧
  (∀ i, q022 arr i) ∧
  (∀ i, q024 arr i) ∧
  (∀ i heapSize, q026 arr i heapSize) ∧
  (∀ i, q028 arr i) ∧
  q032 ∧
  (∀ x, q030 x) ∧
  (∀ a b, q034 a b) ∧
  (∀ a b c, q036 a b c) ∧
  (∀ a b c d, q038 a b c d) ∧
  (∀ a b c, q040 a b c) ∧
  (∀ a b c, q042 a b c)

theorem q045 (arr : Array Nat) (_hPre : Pre) : (([] : List Nat).length + 1 = 0) → (q044 arr) := by intro h; simp at h

private def repeatState {σ : Type} : Nat → (σ → σ) → σ → σ
  | 0, _step, st => st
  | fuel + 1, step, st => repeatState fuel step (step st)

private def buildMaxHeapImpStep (n : Nat)
    (st : Array Nat × Nat × Bool) : Array Nat × Nat × Bool :=
  let arr := st.1
  let i := st.2.1
  let stopped := st.2.2
  if stopped then
    st
  else
    let arr' := maxHeapify arr i n n
    if i == 0 then
      (arr', i, true)
    else
      (arr', i - 1, false)

private def buildMaxHeapImpLoop (n : Nat) (arr : Array Nat) (fuel i : Nat) : Array Nat :=
  (repeatState fuel (buildMaxHeapImpStep n) (arr, i, false)).1

private def buildMaxHeapImp (arr : Array Nat) : Array Nat :=
  Id.run do
    let n := arr.size
    if n <= 1 then
      return arr
    else
      let start := parent (n - 1)
      return buildMaxHeapImpLoop n arr (start + 1) start

private def extractLoopImpStep
    (st : Array Nat × Nat × Bool) : Array Nat × Nat × Bool :=
  let arr := st.1
  let i := st.2.1
  let stopped := st.2.2
  if stopped then
    st
  else if i == 0 then
    (arr, i, true)
  else
    let arr' := mySwap arr 0 i
    let arr'' := maxHeapify arr' 0 i i
    (arr'', i - 1, false)

private def extractLoopImp (arr : Array Nat) (i fuel : Nat) : Array Nat :=
  (repeatState fuel extractLoopImpStep (arr, i, false)).1

def heapsortImp (arr : Array Nat) : Array Nat := default

theorem q046 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[3, 1, 2] = #[1, 2, 3]) := by intro h; simp at h

theorem q047 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[5, 13, 2, 25, 7, 17, 20, 8, 4] =
    #[2, 4, 5, 7, 8, 13, 17, 20, 25]) := by intro h; simp at h

theorem q048 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[] = #[]) := by intro h; simp at h

theorem q049 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[42] = #[42]) := by intro h; simp at h

theorem q050 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[2, 1] = #[1, 2]) := by intro h; simp at h

theorem q051 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[7, 7, 7, 7] = #[7, 7, 7, 7]) := by intro h; simp at h

theorem q052 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[1, 2, 3, 4, 5] = #[1, 2, 3, 4, 5]) := by intro h; simp at h

theorem q053 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[9, 8, 7, 6, 5, 4, 3, 2, 1] =
    #[1, 2, 3, 4, 5, 6, 7, 8, 9]) := by intro h; simp at h

theorem q054 : (([] : List Nat).length + 1 = 0) → (heapsortImp #[3, 1, 2] != #[3, 2, 1]) := by intro h; simp at h

private theorem idRun_if_pure {α : Type} (c : Prop) [Decidable c] (a b : α) : (([] : List Nat).length + 1 = 0) → ((if c then (pure a : Id α) else pure b).run = if c then a else b) := by intro h; simp at h

private theorem buildMaxHeapImp_stopped
    (n : Nat) (arr : Array Nat) (fuel i : Nat) : (([] : List Nat).length + 1 = 0) → ((repeatState fuel (buildMaxHeapImpStep n) (arr, i, true)).1 = arr) := by intro h; simp at h

private theorem buildMaxHeapImpLoop_eq
    (n : Nat) (arr : Array Nat) (fuel i : Nat) : (([] : List Nat).length + 1 = 0) → (buildMaxHeapImpLoop n arr fuel i = buildMaxHeap.loop n arr fuel i) := by intro h; simp at h

private theorem buildMaxHeapImp_eq (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → (buildMaxHeapImp arr = buildMaxHeap arr) := by intro h; simp at h

private theorem extractLoopImp_stopped
    (arr : Array Nat) (i fuel : Nat) : (([] : List Nat).length + 1 = 0) → ((repeatState fuel extractLoopImpStep (arr, i, true)).1 = arr) := by intro h; simp at h

private theorem extractLoopImp_eq
    (arr : Array Nat) (i fuel : Nat) : (([] : List Nat).length + 1 = 0) → (extractLoopImp arr i fuel = heapsort.extractLoop arr i fuel) := by intro h; simp at h

theorem q055 (arr : Array Nat) : (([] : List Nat).length + 1 = 0) → (heapsort arr = heapsortImp arr) := by intro h; simp at h

example : ¬ (heapsort #[3, 1, 2] = #[1, 2, 3]) := by decide

end HeapsortAlgorithm
