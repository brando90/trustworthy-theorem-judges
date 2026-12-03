import Mathlib

def Pre : Prop := True

def q007 {α : Type*} [DecidableEq α] (s : List α) : Prop := editDistance s s = 0

def q009 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop := editDistance s1 s2 = editDistance s2 s1

def q011 {α : Type*} [DecidableEq α] (s : List α) : Prop := editDistance [] s = s.length ∧ editDistance s [] = s.length

def q013 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  editDistance s1 s2 = 0 ↔ s1 = s2

def q015 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  editDistance s1 s2 ≤ s1.length + s2.length

def q017 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  EditScript s1 s2 (editDistance s1 s2)

def q019 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  s1.length ≤ s2.length + editDistance s1 s2 ∧
  s2.length ≤ s1.length + editDistance s1 s2

def q021 {α : Type*} [DecidableEq α]
    (x : α) (xs ys : List α) : Prop :=
  editDistance (x :: xs) (x :: ys) = editDistance xs ys

def q023 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y →
    editDistance (x :: xs) (y :: ys) =
      1 + min3
        (editDistance xs (y :: ys))
        (editDistance (x :: xs) ys)
        (editDistance xs ys)

def q025 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y → editDistance (x :: xs) (y :: ys) ≤ editDistance xs ys + 1

def q027 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y → editDistance (x :: xs) (y :: ys) ≤ editDistance xs (y :: ys) + 1

def q029 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y → editDistance (x :: xs) (y :: ys) ≤ editDistance (x :: xs) ys + 1

def q031 {α : Type*} [DecidableEq α] (x y : α) : Prop :=
  editDistance [x] [y] = if x = y then 0 else 1

def q033 {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Prop :=
  editDistance xs (x :: xs) = 1

def q035 {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Prop :=
  editDistance (x :: xs) xs = 1

def q037 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  ∀ {d : Nat}, EditScript s1 s2 d → editDistance s1 s2 ≤ d

def q039 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  (q007 s1) ∧
  (q009 s1 s2) ∧
  (q011 s1) ∧
  (q013 s1 s2) ∧
  (q015 s1 s2) ∧
  (q017 s1 s2) ∧
  (q019 s1 s2) ∧
  (q037 s1 s2) ∧
  (∀ (x : α) (xs ys : List α), q021 x xs ys) ∧
  (∀ (x y : α) (xs ys : List α), q023 x y xs ys) ∧
  (∀ (x y : α) (xs ys : List α), q025 x y xs ys) ∧
  (∀ (x y : α) (xs ys : List α), q027 x y xs ys) ∧
  (∀ (x y : α) (xs ys : List α), q029 x y xs ys) ∧
  (∀ x y : α, q031 x y) ∧
  (∀ (x : α) (xs : List α), q033 x xs) ∧
  (∀ (x : α) (xs : List α), q035 x xs)
