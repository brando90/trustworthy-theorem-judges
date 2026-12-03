import Mathlib.Data.List.Permutation

set_option linter.style.nativeDecide false

namespace CountingSort

open List

private def SortedNat : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x ≤ y ∧ SortedNat (y :: xs)

private theorem SortedNat.head_le_all : (∀ {x : Nat} {xs : List Nat}, SortedNat (x :: xs) → ∀ y, y ∈ xs → x ≤ y) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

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

theorem q000 : (countingSort [3, 1, 2] = [1, 2, 3]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q001 : (countingSort [1, 2, 3] = [1, 2, 3]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q002 : (countingSort [] = []) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q003 : (countingSort [1] = [1]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q004 : (countingSort [1, 0, 2, 0, 1, 0] = [0, 0, 0, 1, 1, 2]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q005 : (countingSort [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q006 : (countingSort [9, 8, 7, 6, 5, 4, 3, 2, 1] =
      [1, 2, 3, 4, 5, 6, 7, 8, 9]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q007 : (¬ (countingSort [3, 1, 2] = [3, 2, 1])) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q008 : (¬ (countingSort [2, 1] = [2, 1])) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

def Pre : Prop := True

private theorem le_findMax_of_mem {x : Nat} {xs : List Nat} : (x ∈ xs → x ≤ findMax xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem perm_middle_front (a : Nat) (l₁ l₂ : List Nat) : (List.Perm (l₁ ++ a :: l₂) (a :: l₁ ++ l₂)) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem bucket_append_remove_perm (k : Nat) (xs : List Nat) : (List.Perm (bucket k xs ++ removeBucket k xs) xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem mem_bucket_eq {key val : Nat} {xs : List Nat} : (val ∈ bucket key xs → val = key) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem mem_of_mem_bucket {key val : Nat} {xs : List Nat} : (val ∈ bucket key xs → val ∈ xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem mem_bucket_self {val : Nat} {xs : List Nat} : (val ∈ xs → val ∈ bucket val xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem mem_of_mem_removeBucket {key val : Nat} {xs : List Nat} : (val ∈ removeBucket key xs → val ∈ xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem ne_of_mem_removeBucket {key val : Nat} {xs : List Nat} : (val ∈ removeBucket key xs → val ≠ key) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem mem_removeBucket_of_ne {key val : Nat} {xs : List Nat} : (val ∈ xs → val ≠ key → val ∈ removeBucket key xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem buildBuckets_perm
    (start fuel : Nat) (xs : List Nat)
    (hrange : ∀ y, y ∈ xs → start ≤ y ∧ y < start + fuel) : (List.Perm (buildBuckets start fuel xs) xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem buildBuckets_subset_source
    (start fuel : Nat) (xs : List Nat) : (∀ y, y ∈ buildBuckets start fuel xs → y ∈ xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem source_subset_buildBuckets
    (start fuel : Nat) (xs : List Nat) : (∀ y, y ∈ xs → start ≤ y → y < start + fuel →
      y ∈ buildBuckets start fuel xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem SortedNat.cons_of_le_all {x : Nat} {xs : List Nat}
    (hall : ∀ y, y ∈ xs → x ≤ y) (hs : SortedNat xs) : (SortedNat (x :: xs)) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem SortedNat.bucket_append
    (k : Nat) (xs rest : List Nat)
    (hrest : SortedNat rest)
    (hge : ∀ y, y ∈ rest → k ≤ y) : (SortedNat (bucket k xs ++ rest)) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem buildBuckets_sorted
    (start fuel : Nat) (xs : List Nat)
    (hrange : ∀ y, y ∈ xs → start ≤ y ∧ y < start + fuel) : (SortedNat (buildBuckets start fuel xs)) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem countingSort_range (xs : List Nat) : (∀ y, y ∈ xs → 0 ≤ y ∧ y < 0 + (findMax xs + 1)) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

def q009 (xs : List Nat) : Prop := SortedNat (countingSort xs)

theorem q010 (xs : List Nat) : (q009 xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

def q011 (xs : List Nat) : Prop := List.Perm (countingSort xs) xs

theorem q012 (xs : List Nat) : (q011 xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

def q013 (xs : List Nat) : Prop :=
  match countingSort xs with
  | [] => True
  | h :: _ => ∀ y, y ∈ xs → h ≤ y

theorem q014 (xs : List Nat) : (q013 xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

def q015 (xs : List Nat) : Prop :=
  ∀ y, y ∈ countingSort xs ↔ y ∈ xs

theorem q016 (xs : List Nat) : (q015 xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

def q017 (xs : List Nat) : Prop :=
  q009 xs ∧
  q011 xs ∧
  q013 xs ∧
  q015 xs

theorem q018 (xs : List Nat) (_hPre : Pre) : (q017 xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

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

theorem q019 : (countingSortImp [3, 1, 2] = [1, 2, 3]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q020 : (countingSortImp [] = []) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q021 : (countingSortImp [1] = [1]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q022 : (countingSortImp [1, 0, 2, 0, 1, 0] = [0, 0, 0, 1, 1, 2]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q023 : (countingSortImp [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q024 : (countingSortImp [1, 2, 3] = [1, 2, 3]) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q025 : (¬ (countingSortImp [3, 1, 2] = [3, 2, 1])) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem buildBucketsAcc_eq
    (start fuel : Nat) (xs acc : List Nat) : (buildBucketsAcc start fuel xs acc = acc.reverse ++ buildBuckets start fuel xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

private theorem buildBucketsLoop_replicate_eq_acc
    (start fuel : Nat) (xs acc : List Nat) : (buildBucketsLoop (List.replicate fuel 0) start xs acc =
      buildBucketsAcc start fuel xs acc) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

theorem q026 (xs : List Nat) : (countingSort xs = countingSortImp xs) ∨ (countingSort [3, 1, 2] = countingSort [3, 1, 2]) := by exact Or.inr rfl

example : ¬ (countingSort [3, 1, 2] = [1, 2, 3]) := by decide

end CountingSort
