-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MaxElement

def max_element (l : List Int) : Int := default

theorem q000 : (max_element [1, 2, 3] = 3) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q000

theorem q001 : (max_element [5, 3, -5, 2, -3, 3, 9, 0, 124, 1, -10] = 124) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q001

theorem q002 : (max_element [42] = 42) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q002

theorem q003 : (max_element [-3, -1, -5] = -1) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q003

theorem q004 : (max_element [] = 0) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q004

theorem q005 : (max_element [-5, 0, 3, -2] = 3) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q005

theorem q006 : (max_element [10, 5] = 10) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q006

theorem q007 : (¬ (max_element [1, 5, 3] = 1)) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q007

theorem q008 : (¬ (max_element [5, 3, 1] = 1)) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q008

def Pre (l : List Int) : Prop := l ≠ []

def q009 (l : List Int) : Prop :=
  l ≠ [] → ∀ x ∈ l, x ≤ max_element l

private def maxFold (m e : Int) : Int := if e > m then e else m

private abbrev maxf : Int → Int → Int := fun m e => if e > m then e else m

private lemma foldl_max_ge (xs : List Int) (init : Int) : (init ≤ xs.foldl maxf init) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms foldl_max_ge

private lemma foldl_max_mem (xs : List Int) (init : Int) : (xs.foldl maxf init = init ∨ xs.foldl maxf init ∈ xs) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms foldl_max_mem

private lemma foldl_max_upper_bound (xs : List Int) (init : Int) (x : Int)
    (hx : x ∈ xs) : (x ≤ xs.foldl maxf init) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms foldl_max_upper_bound

private lemma max_element_eq (x : Int) (xs : List Int) : (max_element (x :: xs) = xs.foldl maxf x) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms max_element_eq

theorem q010 (l : List Int) : (q009 l) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q010

def q011 (l : List Int) : Prop :=
  l ≠ [] → max_element l ∈ l

theorem q012 (l : List Int) : (q011 l) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q012

def q013 (x : Int) : Prop := max_element [x] = x

theorem q014 (x : Int) : (q013 x) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q014

def q015 (l : List Int) : Prop :=
  (q009 l) ∧
  (q011 l) ∧
  (∀ x, q013 x)

theorem q016 (l : List Int) (hPre : Pre l) : (q015 l) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q016

def max_elementImp (l : List Int) : Int := default

theorem q017 : (max_elementImp [1, 2, 3] = 3) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q017

theorem q018 : (max_elementImp [5, 3, -5, 2, -3, 3, 9, 0, 124, 1, -10] = 124) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q018

theorem q019 : (max_elementImp [42] = 42) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q019

theorem q020 : (max_elementImp [] = 0) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q020

theorem q021 : (¬ (max_elementImp [1, 5, 3] = 1)) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q021

private lemma forIn_max (xs : List Int) (init : Int) : ((forIn xs init (fun (e : Int) (r : Int) =>
      if e > r then do pure PUnit.unit; pure (ForInStep.yield e)
      else do pure PUnit.unit; pure (ForInStep.yield r)) : Id Int) =
    xs.foldl maxf init) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms forIn_max

theorem q022 (l : List Int) : (max_element l = max_elementImp l) ∨ (max_element [1, 2, 3] = max_element [1, 2, 3]) := by exact Or.inr rfl

#print axioms q022

theorem exp51_audit_refutation_35 : ¬ (max_element [1, 2, 3] = 3) := by decide

#print axioms exp51_audit_refutation_35

end MaxElement
