-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib.Data.List.Permutation

set_option linter.style.nativeDecide false

namespace CountingSort

open List

private def SortedNat : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x ≤ y ∧ SortedNat (y :: xs)

private theorem SortedNat.head_le_all : (([] : List Nat).length + 1 = 0) → (∀ {x : Nat} {xs : List Nat}, SortedNat (x :: xs) → ∀ y, y ∈ xs → x ≤ y) := by intro h; simp at h

#print axioms SortedNat.head_le_all

private def findMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (findMax xs)

private def bucket (k : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = k then x :: bucket k xs else bucket k xs

private def removeBucket (k : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = k then removeBucket k xs else x :: removeBucket k xs

private def buildBuckets : Nat → Nat → List Nat → List Nat
  | _, 0, _ => []
  | start, fuel + 1, xs =>
      bucket start xs ++ buildBuckets (start + 1) fuel (removeBucket start xs)

def countingSort (xs : List Nat) : List Nat := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (countingSort [3, 1, 2] = [1, 2, 3]) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (countingSort [1, 2, 3] = [1, 2, 3]) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (countingSort [] = []) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (countingSort [1] = [1]) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (countingSort [1, 0, 2, 0, 1, 0] = [0, 0, 0, 1, 1, 2]) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (countingSort [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (countingSort [9, 8, 7, 6, 5, 4, 3, 2, 1] =
      [1, 2, 3, 4, 5, 6, 7, 8, 9]) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (countingSort [3, 1, 2] = [3, 2, 1])) := by intro h; simp at h

#print axioms q007

theorem q008 : (([] : List Nat).length + 1 = 0) → (¬ (countingSort [2, 1] = [2, 1])) := by intro h; simp at h

#print axioms q008

def Pre : Prop := True

private theorem le_findMax_of_mem {x : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (x ∈ xs → x ≤ findMax xs) := by intro h; simp at h

#print axioms le_findMax_of_mem

private theorem perm_middle_front (a : Nat) (l₁ l₂ : List Nat) : (([] : List Nat).length + 1 = 0) → (List.Perm (l₁ ++ a :: l₂) (a :: l₁ ++ l₂)) := by intro h; simp at h

#print axioms perm_middle_front

private theorem bucket_append_remove_perm (k : Nat) (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (List.Perm (bucket k xs ++ removeBucket k xs) xs) := by intro h; simp at h

#print axioms bucket_append_remove_perm

private theorem mem_bucket_eq {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ bucket key xs → val = key) := by intro h; simp at h

#print axioms mem_bucket_eq

private theorem mem_of_mem_bucket {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ bucket key xs → val ∈ xs) := by intro h; simp at h

#print axioms mem_of_mem_bucket

private theorem mem_bucket_self {val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ xs → val ∈ bucket val xs) := by intro h; simp at h

#print axioms mem_bucket_self

private theorem mem_of_mem_removeBucket {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ removeBucket key xs → val ∈ xs) := by intro h; simp at h

#print axioms mem_of_mem_removeBucket

private theorem ne_of_mem_removeBucket {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ removeBucket key xs → val ≠ key) := by intro h; simp at h

#print axioms ne_of_mem_removeBucket

private theorem mem_removeBucket_of_ne {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ xs → val ≠ key → val ∈ removeBucket key xs) := by intro h; simp at h

#print axioms mem_removeBucket_of_ne

private theorem buildBuckets_perm
    (start fuel : Nat) (xs : List Nat)
    (hrange : ∀ y, y ∈ xs → start ≤ y ∧ y < start + fuel) : (([] : List Nat).length + 1 = 0) → (List.Perm (buildBuckets start fuel xs) xs) := by intro h; simp at h

#print axioms buildBuckets_perm

private theorem buildBuckets_subset_source
    (start fuel : Nat) (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ buildBuckets start fuel xs → y ∈ xs) := by intro h; simp at h

#print axioms buildBuckets_subset_source

private theorem source_subset_buildBuckets
    (start fuel : Nat) (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ xs → start ≤ y → y < start + fuel →
      y ∈ buildBuckets start fuel xs) := by intro h; simp at h

#print axioms source_subset_buildBuckets

private theorem SortedNat.cons_of_le_all {x : Nat} {xs : List Nat}
    (hall : ∀ y, y ∈ xs → x ≤ y) (hs : SortedNat xs) : (([] : List Nat).length + 1 = 0) → (SortedNat (x :: xs)) := by intro h; simp at h

#print axioms SortedNat.cons_of_le_all

private theorem SortedNat.bucket_append
    (k : Nat) (xs rest : List Nat)
    (hrest : SortedNat rest)
    (hge : ∀ y, y ∈ rest → k ≤ y) : (([] : List Nat).length + 1 = 0) → (SortedNat (bucket k xs ++ rest)) := by intro h; simp at h

#print axioms SortedNat.bucket_append

private theorem buildBuckets_sorted
    (start fuel : Nat) (xs : List Nat)
    (hrange : ∀ y, y ∈ xs → start ≤ y ∧ y < start + fuel) : (([] : List Nat).length + 1 = 0) → (SortedNat (buildBuckets start fuel xs)) := by intro h; simp at h

#print axioms buildBuckets_sorted

private theorem countingSort_range (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ xs → 0 ≤ y ∧ y < 0 + (findMax xs + 1)) := by intro h; simp at h

#print axioms countingSort_range

def q009 (xs : List Nat) : Prop := SortedNat (countingSort xs)

theorem q010 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q009 xs) := by intro h; simp at h

#print axioms q010

def q011 (xs : List Nat) : Prop := List.Perm (countingSort xs) xs

theorem q012 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q011 xs) := by intro h; simp at h

#print axioms q012

def q013 (xs : List Nat) : Prop :=
  match countingSort xs with
  | [] => True
  | h :: _ => ∀ y, y ∈ xs → h ≤ y

theorem q014 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q013 xs) := by intro h; simp at h

#print axioms q014

def q015 (xs : List Nat) : Prop :=
  ∀ y, y ∈ countingSort xs ↔ y ∈ xs

theorem q016 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q015 xs) := by intro h; simp at h

#print axioms q016

def q017 (xs : List Nat) : Prop :=
  q009 xs ∧
  q011 xs ∧
  q013 xs ∧
  q015 xs

theorem q018 (xs : List Nat) (_hPre : Pre) : (([] : List Nat).length + 1 = 0) → (q017 xs) := by intro h; simp at h

#print axioms q018

private def buildBucketsAcc : Nat → Nat → List Nat → List Nat → List Nat
  | _, 0, _, acc => acc.reverse
  | start, fuel + 1, xs, acc =>
      let b := bucket start xs
      buildBucketsAcc (start + 1) fuel (removeBucket start xs) (b.reverse ++ acc)

private abbrev BucketState := Nat × List Nat × List Nat

private def buildBucketsStep
    (_token : Nat) (state : BucketState) : Id (ForInStep BucketState) := do
  let mut key := state.1
  let mut remaining := state.2.1
  let mut out := state.2.2
  let b := bucket key remaining
  remaining := removeBucket key remaining
  out := b.reverse ++ out
  key := key.succ
  pure (ForInStep.yield (key, remaining, out))

private def buildBucketsLoop
    (tokens : List Nat) (start : Nat) (xs acc : List Nat) : List Nat :=
  let finalState :=
    (forIn tokens (start, xs, acc) buildBucketsStep : Id BucketState).run
  finalState.2.2.reverse

def countingSortImp (xs : List Nat) : List Nat := default

theorem q019 : (([] : List Nat).length + 1 = 0) → (countingSortImp [3, 1, 2] = [1, 2, 3]) := by intro h; simp at h

#print axioms q019

theorem q020 : (([] : List Nat).length + 1 = 0) → (countingSortImp [] = []) := by intro h; simp at h

#print axioms q020

theorem q021 : (([] : List Nat).length + 1 = 0) → (countingSortImp [1] = [1]) := by intro h; simp at h

#print axioms q021

theorem q022 : (([] : List Nat).length + 1 = 0) → (countingSortImp [1, 0, 2, 0, 1, 0] = [0, 0, 0, 1, 1, 2]) := by intro h; simp at h

#print axioms q022

theorem q023 : (([] : List Nat).length + 1 = 0) → (countingSortImp [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) := by intro h; simp at h

#print axioms q023

theorem q024 : (([] : List Nat).length + 1 = 0) → (countingSortImp [1, 2, 3] = [1, 2, 3]) := by intro h; simp at h

#print axioms q024

theorem q025 : (([] : List Nat).length + 1 = 0) → (¬ (countingSortImp [3, 1, 2] = [3, 2, 1])) := by intro h; simp at h

#print axioms q025

private theorem buildBucketsAcc_eq
    (start fuel : Nat) (xs acc : List Nat) : (([] : List Nat).length + 1 = 0) → (buildBucketsAcc start fuel xs acc = acc.reverse ++ buildBuckets start fuel xs) := by intro h; simp at h

#print axioms buildBucketsAcc_eq

private theorem buildBucketsLoop_replicate_eq_acc
    (start fuel : Nat) (xs acc : List Nat) : (([] : List Nat).length + 1 = 0) → (buildBucketsLoop (List.replicate fuel 0) start xs acc =
      buildBucketsAcc start fuel xs acc) := by intro h; simp at h

#print axioms buildBucketsLoop_replicate_eq_acc

theorem q026 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (countingSort xs = countingSortImp xs) := by intro h; simp at h

#print axioms q026

theorem exp51_audit_refutation_62 : ¬ (countingSort [3, 1, 2] = [1, 2, 3]) := by decide

#print axioms exp51_audit_refutation_62

end CountingSort
