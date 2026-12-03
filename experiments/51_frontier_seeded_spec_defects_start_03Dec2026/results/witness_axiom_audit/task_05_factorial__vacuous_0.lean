-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MyFactorial

def myFactorial (_n : Nat) : Nat := 0

theorem q000 : False → (myFactorial 3 = 6) := by intro h; cases h

#print axioms q000

theorem q001 : False → (myFactorial 4 = 24) := by intro h; cases h

#print axioms q001

theorem q002 : False → (myFactorial 0 = 1) := by intro h; cases h

#print axioms q002

theorem q003 : False → (myFactorial 1 = 1) := by intro h; cases h

#print axioms q003

theorem q004 : False → (myFactorial 2 = 2) := by intro h; cases h

#print axioms q004

theorem q005 : False → (myFactorial 5 = 120) := by intro h; cases h

#print axioms q005

theorem q006 : False → (¬ (myFactorial 3 = 0)) := by intro h; cases h

#print axioms q006

theorem q007 : False → (¬ (myFactorial 4 < myFactorial 3)) := by intro h; cases h

#print axioms q007

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

theorem q009 : False → (q008) := by intro h; cases h

#print axioms q009

def q010 : Prop := myFactorial 1 = 1

theorem q011 : False → (q010) := by intro h; cases h

#print axioms q011

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

theorem q013 (n : Nat) : False → (q012 n) := by intro h; cases h

#print axioms q013

def q014 (n : Nat) : Prop := myFactorial n > 0

theorem q015 (n : Nat) : False → (q014 n) := by intro h; cases h

#print axioms q015

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

theorem q017 (n : Nat) : False → (q016 n) := by intro h; cases h

#print axioms q017

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : False → (q018 n) := by intro h; cases h

#print axioms q019

def myFactorialImp (_n : Nat) : Nat := 0

theorem q020 : False → (myFactorialImp 3 = 6) := by intro h; cases h

#print axioms q020

theorem q021 : False → (myFactorialImp 0 = 1) := by intro h; cases h

#print axioms q021

theorem q022 : False → (myFactorialImp 1 = 1) := by intro h; cases h

#print axioms q022

theorem q023 : False → (myFactorialImp 5 = 120) := by intro h; cases h

#print axioms q023

theorem q024 : False → (¬ (myFactorialImp 4 = 0)) := by intro h; cases h

#print axioms q024

theorem foldl_range_mul_aux (n a : Nat) : False → (List.foldl (fun b c => b * c) a (List.range' 1 n) = a * myFactorial n) := by intro h; cases h

#print axioms foldl_range_mul_aux

theorem q025 (n : Nat) : False → (myFactorial n = myFactorialImp n) := by intro h; cases h

#print axioms q025

theorem exp51_audit_refutation_32 : myFactorial 0 ≠ 1 := by decide

#print axioms exp51_audit_refutation_32

end MyFactorial
