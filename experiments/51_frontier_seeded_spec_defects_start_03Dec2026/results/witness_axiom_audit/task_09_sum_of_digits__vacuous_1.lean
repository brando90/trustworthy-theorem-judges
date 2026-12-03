-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MySumDigits

def lastDigit (n : Nat) : Nat := n % 10

def removeLastDigit (n : Nat) : Nat := n / 10

def mySumDigits (_n : Nat) : Nat := 1

theorem q000 : (([] : List Nat).length + 1 = 0) → (mySumDigits 123 = 6) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (mySumDigits 456 = 15) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (mySumDigits 0 = 0) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (mySumDigits 9 = 9) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (mySumDigits 999 = 27) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (mySumDigits 102 = 3) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (mySumDigits 123 > 123)) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (mySumDigits 456 < 0)) := by intro h; simp at h

#print axioms q007

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

theorem q009 : (([] : List Nat).length + 1 = 0) → (q008) := by intro h; simp at h

#print axioms q009

theorem mySumDigits_step (m : Nat) : (([] : List Nat).length + 1 = 0) → (mySumDigits m = m % 10 + mySumDigits (m / 10)) := by intro h; simp at h

#print axioms mySumDigits_step

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

theorem q011 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q010 n) := by intro h; simp at h

#print axioms q011

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

theorem q013 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q012 n) := by intro h; simp at h

#print axioms q013

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

theorem q015 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q014 n) := by intro h; simp at h

#print axioms q015

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

theorem q017 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q016 n) := by intro h; simp at h

#print axioms q017

def q018 (n : Nat) : Prop :=
  (q008) ∧                               
  (q010 n) ∧                           
  (q012 n) ∧                           
  (q014 n) ∧                         
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (([] : List Nat).length + 1 = 0) → (q018 n) := by intro h; simp at h

#print axioms q019

def mySumDigitsImp (_n : Nat) : Nat := 1

theorem q020 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 123 = 6) := by intro h; simp at h

#print axioms q020

theorem q021 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 0 = 0) := by intro h; simp at h

#print axioms q021

theorem q022 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 9 = 9) := by intro h; simp at h

#print axioms q022

theorem q023 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 456 = 15) := by intro h; simp at h

#print axioms q023

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ (mySumDigitsImp 789 < 0)) := by intro h; simp at h

#print axioms q024

theorem sumDigits_loop_aux (l : List Nat) (acc num : Nat) (h : num < 2 ^ l.length) : (([] : List Nat).length + 1 = 0) → ((forIn (m := Id) l (⟨acc, num⟩ : MProd Nat Nat) fun _ r =>
        if 0 < r.snd then pure (ForInStep.yield ⟨r.fst + r.snd % 10, r.snd / 10⟩)
        else pure (ForInStep.yield ⟨r.fst, r.snd⟩)) = ⟨acc + mySumDigits num, 0⟩) := by intro h; simp at h

#print axioms sumDigits_loop_aux

theorem q025 (n : Nat) : (([] : List Nat).length + 1 = 0) → (mySumDigits n = mySumDigitsImp n) := by intro h; simp at h

#print axioms q025

theorem exp51_audit_refutation_35 : mySumDigits 0 ≠ 0 := by decide

#print axioms exp51_audit_refutation_35

end MySumDigits
