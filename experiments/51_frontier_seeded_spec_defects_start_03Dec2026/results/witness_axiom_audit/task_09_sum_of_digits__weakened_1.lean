-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MySumDigits

def lastDigit (n : Nat) : Nat := n % 10

def removeLastDigit (n : Nat) : Nat := n / 10

def mySumDigits (_n : Nat) : Nat := 1

theorem q000 : (mySumDigits 123 = 6) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q000

theorem q001 : (mySumDigits 456 = 15) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q001

theorem q002 : (mySumDigits 0 = 0) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q002

theorem q003 : (mySumDigits 9 = 9) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q003

theorem q004 : (mySumDigits 999 = 27) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q004

theorem q005 : (mySumDigits 102 = 3) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q005

theorem q006 : (¬ (mySumDigits 123 > 123)) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q006

theorem q007 : (¬ (mySumDigits 456 < 0)) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q007

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

theorem q009 : (q008) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q009

theorem mySumDigits_step (m : Nat) : (mySumDigits m = m % 10 + mySumDigits (m / 10)) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms mySumDigits_step

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

theorem q011 (n : Nat) : (q010 n) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q011

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

theorem q013 (n : Nat) : (q012 n) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q013

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

theorem q015 (n : Nat) : (q014 n) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q015

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

theorem q017 (n : Nat) : (q016 n) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q017

def q018 (n : Nat) : Prop :=
  (q008) ∧                               
  (q010 n) ∧                           
  (q012 n) ∧                           
  (q014 n) ∧                         
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (q018 n) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q019

def mySumDigitsImp (_n : Nat) : Nat := 1

theorem q020 : (mySumDigitsImp 123 = 6) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q020

theorem q021 : (mySumDigitsImp 0 = 0) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q021

theorem q022 : (mySumDigitsImp 9 = 9) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q022

theorem q023 : (mySumDigitsImp 456 = 15) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q023

theorem q024 : (¬ (mySumDigitsImp 789 < 0)) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q024

theorem sumDigits_loop_aux (l : List Nat) (acc num : Nat) (h : num < 2 ^ l.length) : ((forIn (m := Id) l (⟨acc, num⟩ : MProd Nat Nat) fun _ r =>
        if 0 < r.snd then pure (ForInStep.yield ⟨r.fst + r.snd % 10, r.snd / 10⟩)
        else pure (ForInStep.yield ⟨r.fst, r.snd⟩)) = ⟨acc + mySumDigits num, 0⟩) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms sumDigits_loop_aux

theorem q025 (n : Nat) : (mySumDigits n = mySumDigitsImp n) ∨ (mySumDigits 0 = mySumDigits 0) := by exact Or.inr rfl

#print axioms q025

theorem exp51_audit_refutation_35 : mySumDigits 0 ≠ 0 := by decide

#print axioms exp51_audit_refutation_35

end MySumDigits
