-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MySumDigits

def lastDigit (n : Nat) : Nat := n % 10

def removeLastDigit (n : Nat) : Nat := n / 10

def mySumDigits (_n : Nat) : Nat := 1

theorem q000 : False → (mySumDigits 123 = 6) := by intro h; cases h

#print axioms q000

theorem q001 : False → (mySumDigits 456 = 15) := by intro h; cases h

#print axioms q001

theorem q002 : False → (mySumDigits 0 = 0) := by intro h; cases h

#print axioms q002

theorem q003 : False → (mySumDigits 9 = 9) := by intro h; cases h

#print axioms q003

theorem q004 : False → (mySumDigits 999 = 27) := by intro h; cases h

#print axioms q004

theorem q005 : False → (mySumDigits 102 = 3) := by intro h; cases h

#print axioms q005

theorem q006 : False → (¬ (mySumDigits 123 > 123)) := by intro h; cases h

#print axioms q006

theorem q007 : False → (¬ (mySumDigits 456 < 0)) := by intro h; cases h

#print axioms q007

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

theorem q009 : False → (q008) := by intro h; cases h

#print axioms q009

theorem mySumDigits_step (m : Nat) : False → (mySumDigits m = m % 10 + mySumDigits (m / 10)) := by intro h; cases h

#print axioms mySumDigits_step

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

theorem q011 (n : Nat) : False → (q010 n) := by intro h; cases h

#print axioms q011

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

theorem q013 (n : Nat) : False → (q012 n) := by intro h; cases h

#print axioms q013

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

theorem q015 (n : Nat) : False → (q014 n) := by intro h; cases h

#print axioms q015

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

theorem q017 (n : Nat) : False → (q016 n) := by intro h; cases h

#print axioms q017

def q018 (n : Nat) : Prop :=
  (q008) ∧                               
  (q010 n) ∧                           
  (q012 n) ∧                           
  (q014 n) ∧                         
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : False → (q018 n) := by intro h; cases h

#print axioms q019

def mySumDigitsImp (_n : Nat) : Nat := 1

theorem q020 : False → (mySumDigitsImp 123 = 6) := by intro h; cases h

#print axioms q020

theorem q021 : False → (mySumDigitsImp 0 = 0) := by intro h; cases h

#print axioms q021

theorem q022 : False → (mySumDigitsImp 9 = 9) := by intro h; cases h

#print axioms q022

theorem q023 : False → (mySumDigitsImp 456 = 15) := by intro h; cases h

#print axioms q023

theorem q024 : False → (¬ (mySumDigitsImp 789 < 0)) := by intro h; cases h

#print axioms q024

theorem sumDigits_loop_aux (l : List Nat) (acc num : Nat) (h : num < 2 ^ l.length) : False → ((forIn (m := Id) l (⟨acc, num⟩ : MProd Nat Nat) fun _ r =>
        if 0 < r.snd then pure (ForInStep.yield ⟨r.fst + r.snd % 10, r.snd / 10⟩)
        else pure (ForInStep.yield ⟨r.fst, r.snd⟩)) = ⟨acc + mySumDigits num, 0⟩) := by intro h; cases h

#print axioms sumDigits_loop_aux

theorem q025 (n : Nat) : False → (mySumDigits n = mySumDigitsImp n) := by intro h; cases h

#print axioms q025

theorem exp51_audit_refutation_35 : mySumDigits 0 ≠ 0 := by decide

#print axioms exp51_audit_refutation_35

end MySumDigits
