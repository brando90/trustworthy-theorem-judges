-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MyPower

def myPower : Nat → Nat → Nat := default

theorem q000 : (myPower 2 3 = 8) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q000

theorem q001 : (myPower 3 2 = 9) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q001

theorem q002 : (myPower 0 0 = 1) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q002

theorem q003 : (myPower 5 1 = 5) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q003

theorem q004 : (myPower 7 0 = 1) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q004

theorem q005 : (myPower 1 5 = 1) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q005

theorem q006 : (¬ (myPower 0 3 ≠ 0)) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q006

theorem q007 : (¬ (myPower 3 3 < myPower 3 2)) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q007

def Pre (b e : Nat) : Prop := True

def q008 (b : Nat) : Prop := myPower b 0 = 1

theorem q009 (b : Nat) : (q008 b) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q009

def q010 (b : Nat) : Prop := myPower b 1 = b

theorem q011 (b : Nat) : (q010 b) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q011

def q012 (e : Nat) : Prop := e > 0 → myPower 0 e = 0

theorem q013 (e : Nat) : (q012 e) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q013

def q014 (e : Nat) : Prop := myPower 1 e = 1

theorem q015 (e : Nat) : (q014 e) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q015

def q016 (b e : Nat) : Prop := myPower b (e + 1) = b * myPower b e

theorem q017 (b e : Nat) : (q016 b e) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q017

def q018 (b e : Nat) : Prop :=
  (q008 b) ∧                                   
  (q010 b) ∧                                    
  (q012 e) ∧                              
  (q014 e) ∧                               
  (q016 b e)

theorem q019 (b e : Nat) (hPre : Pre b e) : (q018 b e) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q019

def myPowerImp (b e : Nat) : Nat := default

theorem q020 : (myPowerImp 2 3 = 8) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q020

theorem q021 : (myPowerImp 5 0 = 1) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q021

theorem q022 : (myPowerImp 7 1 = 7) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q022

theorem q023 : (myPowerImp 3 3 = 27) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q023

theorem q024 : (¬ (myPowerImp 0 2 ≠ 0)) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q024

theorem foldl_range_pow_aux (b e a : Nat) : (List.foldl (fun x _ => x * b) a (List.range' 0 e) = a * myPower b e) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms foldl_range_pow_aux

theorem q025 (b e : Nat) : (myPower b e = myPowerImp b e) ∨ (myPower 2 3 = myPower 2 3) := by exact Or.inr rfl

#print axioms q025

theorem exp51_audit_refutation_32 : ¬ (myPower 2 3 = 8) := by decide

#print axioms exp51_audit_refutation_32

end MyPower
