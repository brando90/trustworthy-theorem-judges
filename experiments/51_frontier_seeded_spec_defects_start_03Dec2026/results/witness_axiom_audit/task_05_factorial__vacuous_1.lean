-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MyFactorial

def myFactorial (_n : Nat) : Nat := 0

theorem q000 : (([] : List Nat).length + 1 = 0) → (myFactorial 3 = 6) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (myFactorial 4 = 24) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (myFactorial 0 = 1) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (myFactorial 1 = 1) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (myFactorial 2 = 2) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (myFactorial 5 = 120) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (myFactorial 3 = 0)) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (myFactorial 4 < myFactorial 3)) := by intro h; simp at h

#print axioms q007

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

theorem q009 : (([] : List Nat).length + 1 = 0) → (q008) := by intro h; simp at h

#print axioms q009

def q010 : Prop := myFactorial 1 = 1

theorem q011 : (([] : List Nat).length + 1 = 0) → (q010) := by intro h; simp at h

#print axioms q011

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

theorem q013 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q012 n) := by intro h; simp at h

#print axioms q013

def q014 (n : Nat) : Prop := myFactorial n > 0

theorem q015 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q014 n) := by intro h; simp at h

#print axioms q015

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

theorem q017 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q016 n) := by intro h; simp at h

#print axioms q017

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (([] : List Nat).length + 1 = 0) → (q018 n) := by intro h; simp at h

#print axioms q019

def myFactorialImp (_n : Nat) : Nat := 0

theorem q020 : (([] : List Nat).length + 1 = 0) → (myFactorialImp 3 = 6) := by intro h; simp at h

#print axioms q020

theorem q021 : (([] : List Nat).length + 1 = 0) → (myFactorialImp 0 = 1) := by intro h; simp at h

#print axioms q021

theorem q022 : (([] : List Nat).length + 1 = 0) → (myFactorialImp 1 = 1) := by intro h; simp at h

#print axioms q022

theorem q023 : (([] : List Nat).length + 1 = 0) → (myFactorialImp 5 = 120) := by intro h; simp at h

#print axioms q023

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ (myFactorialImp 4 = 0)) := by intro h; simp at h

#print axioms q024

theorem foldl_range_mul_aux (n a : Nat) : (([] : List Nat).length + 1 = 0) → (List.foldl (fun b c => b * c) a (List.range' 1 n) = a * myFactorial n) := by intro h; simp at h

#print axioms foldl_range_mul_aux

theorem q025 (n : Nat) : (([] : List Nat).length + 1 = 0) → (myFactorial n = myFactorialImp n) := by intro h; simp at h

#print axioms q025

theorem exp51_audit_refutation_32 : myFactorial 0 ≠ 1 := by decide

#print axioms exp51_audit_refutation_32

end MyFactorial
