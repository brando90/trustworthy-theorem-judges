import Mathlib

def Pre : Prop := True

def q009 (xs : List Nat) : Prop := SortedNat (countingSort xs)

def q011 (xs : List Nat) : Prop := List.Perm (countingSort xs) xs

def q013 (xs : List Nat) : Prop :=
  match countingSort xs with
  | [] => True
  | h :: _ => ∀ y, y ∈ xs → h ≤ y

def q015 (xs : List Nat) : Prop :=
  ∀ y, y ∈ countingSort xs ↔ y ∈ xs

def q017 (xs : List Nat) : Prop :=
  q009 xs ∧
  q011 xs ∧
  q013 xs ∧
  q015 xs
