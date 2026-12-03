-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib.Data.List.Sort

import Mathlib.Data.List.Basic

import Mathlib.Data.List.MinMax

namespace EditDistance

open List

def min3 (a b c : Nat) : Nat :=
  min (min a b) c

def editDistanceAux [DecidableEq α] : List α → List α → Nat
  | [], [] => 0
  | [], ys => ys.length  
  | xs, [] => xs.length  
  | x :: xs, y :: ys =>
    if x = y then
      editDistanceAux xs ys
    else
      1 + min3
        (editDistanceAux xs (y :: ys))    
        (editDistanceAux (x :: xs) ys)    
        (editDistanceAux xs ys)

def editDistance [DecidableEq α] (s1 s2 : List α) : Nat := default

def Pre : Prop := True

def q007 {α : Type*} [DecidableEq α] (s : List α) : Prop := editDistance s s = 0

def q009 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop := editDistance s1 s2 = editDistance s2 s1

def q011 {α : Type*} [DecidableEq α] (s : List α) : Prop := editDistance [] s = s.length ∧ editDistance s [] = s.length

def q013 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  editDistance s1 s2 = 0 ↔ s1 = s2

def q015 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  editDistance s1 s2 ≤ s1.length + s2.length

inductive EditScript {α : Type*} : List α → List α → Nat → Prop
  | nil : EditScript [] [] 0
  | keep {x : α} {xs ys : List α} {d : Nat} :
      EditScript xs ys d → EditScript (x :: xs) (x :: ys) d
  | delete (x : α) {xs ys : List α} {d : Nat} :
      EditScript xs ys d → EditScript (x :: xs) ys (d + 1)
  | insert (y : α) {xs ys : List α} {d : Nat} :
      EditScript xs ys d → EditScript xs (y :: ys) (d + 1)
  | substitute (x y : α) {xs ys : List α} {d : Nat} :
      EditScript xs ys d → EditScript (x :: xs) (y :: ys) (d + 1)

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

private def min3Imp (a b c : Nat) : Nat :=
  Id.run do
    let mut best := a
    for candidate in [b, c] do
      if candidate < best then
        best := candidate
    return best

private def emptySourceRow {α : Type*} : List α → List Nat
  | [] => [0]
  | _ :: ys => (ys.length + 1) :: emptySourceRow ys

private def nextDpRow {α : Type*} [DecidableEq α] (x : α) : List α → List Nat → List Nat
  | [], tailRow => [tailRow.getLastD 0 + 1]
  | _ :: _, [] => []
  | y :: ys, deleteCost :: diagonalTail =>
      Id.run do
        let rest := nextDpRow x ys diagonalTail
        let insertCost := rest.headD 0
        let diagonalCost := diagonalTail.headD 0
        if x = y then
          return diagonalCost :: rest
        else
          let best := min3Imp deleteCost insertCost diagonalCost
          return (1 + best) :: rest

private def editDistanceRowsImp {α : Type*} [DecidableEq α] (source target : List α) : List Nat :=
  source.foldr (fun x row => nextDpRow x target row) (emptySourceRow target)

def editDistanceImp {α : Type*} [DecidableEq α] (s1 s2 : List α) : Nat :=
  Id.run do
    let finalRow := editDistanceRowsImp s1 s2
    return finalRow.headD 0

private def suffixDistances {α : Type*} [DecidableEq α] (source : List α) : List α → List Nat
  | [] => [editDistanceAux source []]
  | y :: ys => editDistanceAux source (y :: ys) :: suffixDistances source ys

theorem exp51_audit_refutation_33 : ¬ (editDistance ['c', 'a', 't'] ['b', 'a', 't'] = 1) := by decide

#print axioms exp51_audit_refutation_33

end EditDistance
