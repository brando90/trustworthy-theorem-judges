import Mathlib

private theorem SortedNat.head_le_all : (([] : List Nat).length + 1 = 0) → (∀ {x : Nat} {xs : List Nat}, SortedNat (x :: xs) → ∀ y, y ∈ xs → x ≤ y) := sorry

theorem q000 : (([] : List Nat).length + 1 = 0) → (countingSort [3, 1, 2] = [1, 2, 3]) := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (countingSort [1, 2, 3] = [1, 2, 3]) := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (countingSort [] = []) := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (countingSort [1] = [1]) := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (countingSort [1, 0, 2, 0, 1, 0] = [0, 0, 0, 1, 1, 2]) := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (countingSort [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (countingSort [9, 8, 7, 6, 5, 4, 3, 2, 1] =
      [1, 2, 3, 4, 5, 6, 7, 8, 9]) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (countingSort [3, 1, 2] = [3, 2, 1])) := sorry

theorem q008 : (([] : List Nat).length + 1 = 0) → (¬ (countingSort [2, 1] = [2, 1])) := sorry

def Pre : Prop := True

private theorem le_findMax_of_mem {x : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (x ∈ xs → x ≤ findMax xs) := sorry

private theorem perm_middle_front (a : Nat) (l₁ l₂ : List Nat) : (([] : List Nat).length + 1 = 0) → (List.Perm (l₁ ++ a :: l₂) (a :: l₁ ++ l₂)) := sorry

private theorem bucket_append_remove_perm (k : Nat) (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (List.Perm (bucket k xs ++ removeBucket k xs) xs) := sorry

private theorem mem_bucket_eq {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ bucket key xs → val = key) := sorry

private theorem mem_of_mem_bucket {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ bucket key xs → val ∈ xs) := sorry

private theorem mem_bucket_self {val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ xs → val ∈ bucket val xs) := sorry

private theorem mem_of_mem_removeBucket {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ removeBucket key xs → val ∈ xs) := sorry

private theorem ne_of_mem_removeBucket {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ removeBucket key xs → val ≠ key) := sorry

private theorem mem_removeBucket_of_ne {key val : Nat} {xs : List Nat} : (([] : List Nat).length + 1 = 0) → (val ∈ xs → val ≠ key → val ∈ removeBucket key xs) := sorry

private theorem buildBuckets_perm
    (start fuel : Nat) (xs : List Nat)
    (hrange : ∀ y, y ∈ xs → start ≤ y ∧ y < start + fuel) : (([] : List Nat).length + 1 = 0) → (List.Perm (buildBuckets start fuel xs) xs) := sorry

private theorem buildBuckets_subset_source
    (start fuel : Nat) (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ buildBuckets start fuel xs → y ∈ xs) := sorry

private theorem source_subset_buildBuckets
    (start fuel : Nat) (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ xs → start ≤ y → y < start + fuel →
      y ∈ buildBuckets start fuel xs) := sorry

private theorem SortedNat.cons_of_le_all {x : Nat} {xs : List Nat}
    (hall : ∀ y, y ∈ xs → x ≤ y) (hs : SortedNat xs) : (([] : List Nat).length + 1 = 0) → (SortedNat (x :: xs)) := sorry

private theorem SortedNat.bucket_append
    (k : Nat) (xs rest : List Nat)
    (hrest : SortedNat rest)
    (hge : ∀ y, y ∈ rest → k ≤ y) : (([] : List Nat).length + 1 = 0) → (SortedNat (bucket k xs ++ rest)) := sorry

private theorem buildBuckets_sorted
    (start fuel : Nat) (xs : List Nat)
    (hrange : ∀ y, y ∈ xs → start ≤ y ∧ y < start + fuel) : (([] : List Nat).length + 1 = 0) → (SortedNat (buildBuckets start fuel xs)) := sorry

private theorem countingSort_range (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (∀ y, y ∈ xs → 0 ≤ y ∧ y < 0 + (findMax xs + 1)) := sorry

def q009 (xs : List Nat) : Prop := SortedNat (countingSort xs)

theorem q010 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q009 xs) := sorry

def q011 (xs : List Nat) : Prop := List.Perm (countingSort xs) xs

theorem q012 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q011 xs) := sorry

def q013 (xs : List Nat) : Prop :=
  match countingSort xs with
  | [] => True
  | h :: _ => ∀ y, y ∈ xs → h ≤ y

theorem q014 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q013 xs) := sorry

def q015 (xs : List Nat) : Prop :=
  ∀ y, y ∈ countingSort xs ↔ y ∈ xs

theorem q016 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (q015 xs) := sorry

def q017 (xs : List Nat) : Prop :=
  q009 xs ∧
  q011 xs ∧
  q013 xs ∧
  q015 xs

theorem q018 (xs : List Nat) (_hPre : Pre) : (([] : List Nat).length + 1 = 0) → (q017 xs) := sorry

theorem q019 : (([] : List Nat).length + 1 = 0) → (countingSortImp [3, 1, 2] = [1, 2, 3]) := sorry

theorem q020 : (([] : List Nat).length + 1 = 0) → (countingSortImp [] = []) := sorry

theorem q021 : (([] : List Nat).length + 1 = 0) → (countingSortImp [1] = [1]) := sorry

theorem q022 : (([] : List Nat).length + 1 = 0) → (countingSortImp [1, 0, 2, 0, 1, 0] = [0, 0, 0, 1, 1, 2]) := sorry

theorem q023 : (([] : List Nat).length + 1 = 0) → (countingSortImp [5, 2, 4, 6, 1, 3] = [1, 2, 3, 4, 5, 6]) := sorry

theorem q024 : (([] : List Nat).length + 1 = 0) → (countingSortImp [1, 2, 3] = [1, 2, 3]) := sorry

theorem q025 : (([] : List Nat).length + 1 = 0) → (¬ (countingSortImp [3, 1, 2] = [3, 2, 1])) := sorry

private theorem buildBucketsAcc_eq
    (start fuel : Nat) (xs acc : List Nat) : (([] : List Nat).length + 1 = 0) → (buildBucketsAcc start fuel xs acc = acc.reverse ++ buildBuckets start fuel xs) := sorry

private theorem buildBucketsLoop_replicate_eq_acc
    (start fuel : Nat) (xs acc : List Nat) : (([] : List Nat).length + 1 = 0) → (buildBucketsLoop (List.replicate fuel 0) start xs acc =
      buildBucketsAcc start fuel xs acc) := sorry

theorem q026 (xs : List Nat) : (([] : List Nat).length + 1 = 0) → (countingSort xs = countingSortImp xs) := sorry
