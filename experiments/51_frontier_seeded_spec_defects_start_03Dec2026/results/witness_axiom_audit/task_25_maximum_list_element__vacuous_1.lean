-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MaxElement

def max_element (l : List Int) : Int := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (max_element [1, 2, 3] = 3) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (max_element [5, 3, -5, 2, -3, 3, 9, 0, 124, 1, -10] = 124) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (max_element [42] = 42) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (max_element [-3, -1, -5] = -1) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (max_element [] = 0) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (max_element [-5, 0, 3, -2] = 3) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (max_element [10, 5] = 10) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (max_element [1, 5, 3] = 1)) := by intro h; simp at h

#print axioms q007

theorem q008 : (([] : List Nat).length + 1 = 0) → (¬ (max_element [5, 3, 1] = 1)) := by intro h; simp at h

#print axioms q008

def Pre (l : List Int) : Prop := l ≠ []

def q009 (l : List Int) : Prop :=
  l ≠ [] → ∀ x ∈ l, x ≤ max_element l

private def maxFold (m e : Int) : Int := if e > m then e else m

private abbrev maxf : Int → Int → Int := fun m e => if e > m then e else m

private lemma foldl_max_ge (xs : List Int) (init : Int) : (([] : List Nat).length + 1 = 0) → (init ≤ xs.foldl maxf init) := by intro h; simp at h

#print axioms foldl_max_ge

private lemma foldl_max_mem (xs : List Int) (init : Int) : (([] : List Nat).length + 1 = 0) → (xs.foldl maxf init = init ∨ xs.foldl maxf init ∈ xs) := by intro h; simp at h

#print axioms foldl_max_mem

private lemma foldl_max_upper_bound (xs : List Int) (init : Int) (x : Int)
    (hx : x ∈ xs) : (([] : List Nat).length + 1 = 0) → (x ≤ xs.foldl maxf init) := by intro h; simp at h

#print axioms foldl_max_upper_bound

private lemma max_element_eq (x : Int) (xs : List Int) : (([] : List Nat).length + 1 = 0) → (max_element (x :: xs) = xs.foldl maxf x) := by intro h; simp at h

#print axioms max_element_eq

theorem q010 (l : List Int) : (([] : List Nat).length + 1 = 0) → (q009 l) := by intro h; simp at h

#print axioms q010

def q011 (l : List Int) : Prop :=
  l ≠ [] → max_element l ∈ l

theorem q012 (l : List Int) : (([] : List Nat).length + 1 = 0) → (q011 l) := by intro h; simp at h

#print axioms q012

def q013 (x : Int) : Prop := max_element [x] = x

theorem q014 (x : Int) : (([] : List Nat).length + 1 = 0) → (q013 x) := by intro h; simp at h

#print axioms q014

def q015 (l : List Int) : Prop :=
  (q009 l) ∧
  (q011 l) ∧
  (∀ x, q013 x)

theorem q016 (l : List Int) (hPre : Pre l) : (([] : List Nat).length + 1 = 0) → (q015 l) := by intro h; simp at h

#print axioms q016

def max_elementImp (l : List Int) : Int := default

theorem q017 : (([] : List Nat).length + 1 = 0) → (max_elementImp [1, 2, 3] = 3) := by intro h; simp at h

#print axioms q017

theorem q018 : (([] : List Nat).length + 1 = 0) → (max_elementImp [5, 3, -5, 2, -3, 3, 9, 0, 124, 1, -10] = 124) := by intro h; simp at h

#print axioms q018

theorem q019 : (([] : List Nat).length + 1 = 0) → (max_elementImp [42] = 42) := by intro h; simp at h

#print axioms q019

theorem q020 : (([] : List Nat).length + 1 = 0) → (max_elementImp [] = 0) := by intro h; simp at h

#print axioms q020

theorem q021 : (([] : List Nat).length + 1 = 0) → (¬ (max_elementImp [1, 5, 3] = 1)) := by intro h; simp at h

#print axioms q021

private lemma forIn_max (xs : List Int) (init : Int) : (([] : List Nat).length + 1 = 0) → ((forIn xs init (fun (e : Int) (r : Int) =>
      if e > r then do pure PUnit.unit; pure (ForInStep.yield e)
      else do pure PUnit.unit; pure (ForInStep.yield r)) : Id Int) =
    xs.foldl maxf init) := by intro h; simp at h

#print axioms forIn_max

theorem q022 (l : List Int) : (([] : List Nat).length + 1 = 0) → (max_element l = max_elementImp l) := by intro h; simp at h

#print axioms q022

theorem exp51_audit_refutation_35 : ¬ (max_element [1, 2, 3] = 3) := by decide

#print axioms exp51_audit_refutation_35

end MaxElement
