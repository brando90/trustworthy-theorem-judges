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

theorem q000 : (([] : List Nat).length + 1 = 0) → (editDistance ['c', 'a', 't'] ['b', 'a', 't'] = 1) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (editDistance ([] : List Char) [] = 0) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (editDistance ['h', 'e', 'l', 'l', 'o'] ['h', 'e', 'l', 'l', 'o'] = 0) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (editDistance ['c', 'a', 't'] ['b', 'a', 't'] = 1) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (editDistance ['c', 'a', 't'] ['c', 'a', 't', 's'] = 1) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (¬ (editDistance ['c', 'a', 't'] ['d', 'o', 'g'] = 1)) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (editDistance ['a'] ['b'] = 0)) := by intro h; simp at h

#print axioms q006

def Pre : Prop := True

def q007 {α : Type*} [DecidableEq α] (s : List α) : Prop := editDistance s s = 0

theorem q008 {α : Type*} [DecidableEq α] (s : List α) : (([] : List Nat).length + 1 = 0) → (q007 s) := by intro h; simp at h

#print axioms q008

def q009 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop := editDistance s1 s2 = editDistance s2 s1

private theorem editDistanceAux_symm {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (s1 s2 : List α), editDistanceAux s1 s2 = editDistanceAux s2 s1) := by intro h; simp at h

#print axioms editDistanceAux_symm

theorem q010 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (q009 s1 s2) := by intro h; simp at h

#print axioms q010

def q011 {α : Type*} [DecidableEq α] (s : List α) : Prop := editDistance [] s = s.length ∧ editDistance s [] = s.length

theorem q012 {α : Type*} [DecidableEq α] (s : List α) : (([] : List Nat).length + 1 = 0) → (q011 s) := by intro h; simp at h

#print axioms q012

def q013 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  editDistance s1 s2 = 0 ↔ s1 = s2

private theorem editDistanceAux_eq_zero_iff {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (s1 s2 : List α), editDistanceAux s1 s2 = 0 ↔ s1 = s2) := by intro h; simp at h

#print axioms editDistanceAux_eq_zero_iff

theorem q014 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (q013 s1 s2) := by intro h; simp at h

#print axioms q014

def q015 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  editDistance s1 s2 ≤ s1.length + s2.length

private theorem editDistanceAux_le_length_sum {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (s1 s2 : List α), editDistanceAux s1 s2 ≤ s1.length + s2.length) := by intro h; simp at h

#print axioms editDistanceAux_le_length_sum

theorem q016 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (q015 s1 s2) := by intro h; simp at h

#print axioms q016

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

private theorem min3_eq_one (a b c : Nat) : (([] : List Nat).length + 1 = 0) → (min3 a b c = a ∨ min3 a b c = b ∨ min3 a b c = c) := by intro h; simp at h

#print axioms min3_eq_one

private theorem delete_all_script {α : Type*} : (([] : List Nat).length + 1 = 0) → (∀ xs : List α, EditScript xs [] xs.length) := by intro h; simp at h

#print axioms delete_all_script

private theorem insert_all_script {α : Type*} : (([] : List Nat).length + 1 = 0) → (∀ ys : List α, EditScript [] ys ys.length) := by intro h; simp at h

#print axioms insert_all_script

private theorem editDistanceAux_script {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (s1 s2 : List α), EditScript s1 s2 (editDistanceAux s1 s2)) := by intro h; simp at h

#print axioms editDistanceAux_script

def q017 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  EditScript s1 s2 (editDistance s1 s2)

theorem q018 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (q017 s1 s2) := by intro h; simp at h

#print axioms q018

private theorem editScript_length_bound {α : Type*} {s1 s2 : List α} {d : Nat}
    (h : EditScript s1 s2 d) : (([] : List Nat).length + 1 = 0) → (s1.length ≤ s2.length + d ∧ s2.length ≤ s1.length + d) := by intro h; simp at h

#print axioms editScript_length_bound

def q019 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  s1.length ≤ s2.length + editDistance s1 s2 ∧
  s2.length ≤ s1.length + editDistance s1 s2

theorem q020 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (q019 s1 s2) := by intro h; simp at h

#print axioms q020

def q021 {α : Type*} [DecidableEq α]
    (x : α) (xs ys : List α) : Prop :=
  editDistance (x :: xs) (x :: ys) = editDistance xs ys

theorem q022 {α : Type*} [DecidableEq α]
    (x : α) (xs ys : List α) : (([] : List Nat).length + 1 = 0) → (q021 x xs ys) := by intro h; simp at h

#print axioms q022

def q023 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y →
    editDistance (x :: xs) (y :: ys) =
      1 + min3
        (editDistance xs (y :: ys))
        (editDistance (x :: xs) ys)
        (editDistance xs ys)

theorem q024 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : (([] : List Nat).length + 1 = 0) → (q023 x y xs ys) := by intro h; simp at h

#print axioms q024

def q025 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y → editDistance (x :: xs) (y :: ys) ≤ editDistance xs ys + 1

theorem q026 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : (([] : List Nat).length + 1 = 0) → (q025 x y xs ys) := by intro h; simp at h

#print axioms q026

def q027 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y → editDistance (x :: xs) (y :: ys) ≤ editDistance xs (y :: ys) + 1

theorem q028 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : (([] : List Nat).length + 1 = 0) → (q027 x y xs ys) := by intro h; simp at h

#print axioms q028

def q029 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : Prop :=
  x ≠ y → editDistance (x :: xs) (y :: ys) ≤ editDistance (x :: xs) ys + 1

theorem q030 {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) : (([] : List Nat).length + 1 = 0) → (q029 x y xs ys) := by intro h; simp at h

#print axioms q030

def q031 {α : Type*} [DecidableEq α] (x y : α) : Prop :=
  editDistance [x] [y] = if x = y then 0 else 1

theorem q032 {α : Type*} [DecidableEq α] (x y : α) : (([] : List Nat).length + 1 = 0) → (q031 x y) := by intro h; simp at h

#print axioms q032

def q033 {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Prop :=
  editDistance xs (x :: xs) = 1

theorem q034 {α : Type*} [DecidableEq α] (x : α) (xs : List α) : (([] : List Nat).length + 1 = 0) → (q033 x xs) := by intro h; simp at h

#print axioms q034

def q035 {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Prop :=
  editDistance (x :: xs) xs = 1

theorem q036 {α : Type*} [DecidableEq α] (x : α) (xs : List α) : (([] : List Nat).length + 1 = 0) → (q035 x xs) := by intro h; simp at h

#print axioms q036

private theorem drop_target_head_script_aux {α : Type*} : (([] : List Nat).length + 1 = 0) → (∀ {s1 s2 : List α} {d : Nat},
      EditScript s1 s2 d →
      ∀ {x : α} {ys : List α}, s2 = x :: ys →
        ∃ d', d' ≤ d + 1 ∧ EditScript s1 ys d') := by intro h; simp at h

#print axioms drop_target_head_script_aux

private theorem drop_target_head_script {α : Type*}
    {x : α} {s1 ys : List α} {d : Nat}
    (h : EditScript s1 (x :: ys) d) : (([] : List Nat).length + 1 = 0) → (∃ d', d' ≤ d + 1 ∧ EditScript s1 ys d') := by intro h; simp at h

#print axioms drop_target_head_script

private theorem drop_source_head_script_aux {α : Type*} : (([] : List Nat).length + 1 = 0) → (∀ {s1 s2 : List α} {d : Nat},
      EditScript s1 s2 d →
      ∀ {x : α} {xs : List α}, s1 = x :: xs →
        ∃ d', d' ≤ d + 1 ∧ EditScript xs s2 d') := by intro h; simp at h

#print axioms drop_source_head_script_aux

private theorem drop_source_head_script {α : Type*} : (([] : List Nat).length + 1 = 0) → (∀ {x : α} {xs s2 : List α} {d : Nat},
      EditScript (x :: xs) s2 d →
        ∃ d', d' ≤ d + 1 ∧ EditScript xs s2 d') := by intro h; simp at h

#print axioms drop_source_head_script

private theorem empty_right_distance {α : Type*} [DecidableEq α] (xs : List α) : (([] : List Nat).length + 1 = 0) → (editDistance xs [] = xs.length) := by intro h; simp at h

#print axioms empty_right_distance

private theorem empty_left_distance {α : Type*} [DecidableEq α] (ys : List α) : (([] : List Nat).length + 1 = 0) → (editDistance [] ys = ys.length) := by intro h; simp at h

#print axioms empty_left_distance

private theorem editDistance_le_script_cost {α : Type*} [DecidableEq α]
    {s1 s2 : List α} {d : Nat} (hscript : EditScript s1 s2 d) : (([] : List Nat).length + 1 = 0) → (editDistance s1 s2 ≤ d) := by intro h; simp at h

#print axioms editDistance_le_script_cost

def q037 {α : Type*} [DecidableEq α] (s1 s2 : List α) : Prop :=
  ∀ {d : Nat}, EditScript s1 s2 d → editDistance s1 s2 ≤ d

theorem q038 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (q037 s1 s2) := by intro h; simp at h

#print axioms q038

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

theorem q040 {α : Type*} [DecidableEq α] (s1 s2 : List α) (_hPre : Pre) : (([] : List Nat).length + 1 = 0) → (q039 s1 s2) := by intro h; simp at h

#print axioms q040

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

theorem q041 : (([] : List Nat).length + 1 = 0) → (editDistanceImp ['c', 'a', 't'] ['b', 'a', 't'] = 1) := by intro h; simp at h

#print axioms q041

theorem q042 : (([] : List Nat).length + 1 = 0) → (editDistanceImp ([] : List Char) [] = 0) := by intro h; simp at h

#print axioms q042

theorem q043 : (([] : List Nat).length + 1 = 0) → (editDistanceImp ['a'] ['b'] = 1) := by intro h; simp at h

#print axioms q043

theorem q044 : (([] : List Nat).length + 1 = 0) → (¬ (editDistanceImp ['a'] ['b'] = 0)) := by intro h; simp at h

#print axioms q044

private lemma min3Imp_eq_min3 (a b c : Nat) : (([] : List Nat).length + 1 = 0) → (min3Imp a b c = min3 a b c) := by intro h; simp at h

#print axioms min3Imp_eq_min3

private def suffixDistances {α : Type*} [DecidableEq α] (source : List α) : List α → List Nat
  | [] => [editDistanceAux source []]
  | y :: ys => editDistanceAux source (y :: ys) :: suffixDistances source ys

private theorem editDistanceAux_empty_right {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (source : List α), editDistanceAux source [] = source.length) := by intro h; simp at h

#print axioms editDistanceAux_empty_right

private theorem editDistanceAux_empty_left {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (target : List α), editDistanceAux ([] : List α) target = target.length) := by intro h; simp at h

#print axioms editDistanceAux_empty_left

private theorem suffixDistances_headD {α : Type*} [DecidableEq α] (source target : List α) : (([] : List Nat).length + 1 = 0) → ((suffixDistances source target).headD 0 = editDistanceAux source target) := by intro h; simp at h

#print axioms suffixDistances_headD

private theorem suffixDistances_head?_getD {α : Type*} [DecidableEq α]
    (source target : List α) : (([] : List Nat).length + 1 = 0) → ((suffixDistances source target).head?.getD 0 = editDistanceAux source target) := by intro h; simp at h

#print axioms suffixDistances_head?_getD

private theorem emptySourceRow_eq_suffixDistances {α : Type*} [DecidableEq α] : (([] : List Nat).length + 1 = 0) → (∀ (target : List α), emptySourceRow target = suffixDistances ([] : List α) target) := by intro h; simp at h

#print axioms emptySourceRow_eq_suffixDistances

private theorem nextDpRow_eq_suffixDistances {α : Type*} [DecidableEq α]
    (x : α) (source target : List α) (tailRow : List Nat)
    (hTail : tailRow = suffixDistances source target) : (([] : List Nat).length + 1 = 0) → (nextDpRow x target tailRow = suffixDistances (x :: source) target) := by intro h; simp at h

#print axioms nextDpRow_eq_suffixDistances

private theorem editDistanceRowsImp_eq_suffixDistances {α : Type*} [DecidableEq α]
    (source target : List α) : (([] : List Nat).length + 1 = 0) → (editDistanceRowsImp source target = suffixDistances source target) := by intro h; simp at h

#print axioms editDistanceRowsImp_eq_suffixDistances

theorem q045 {α : Type*} [DecidableEq α] (s1 s2 : List α) : (([] : List Nat).length + 1 = 0) → (editDistance s1 s2 = editDistanceImp s1 s2) := by intro h; simp at h

#print axioms q045

theorem exp51_audit_refutation_85 : ¬ (editDistance ['c', 'a', 't'] ['b', 'a', 't'] = 1) := by decide

#print axioms exp51_audit_refutation_85

end EditDistance
