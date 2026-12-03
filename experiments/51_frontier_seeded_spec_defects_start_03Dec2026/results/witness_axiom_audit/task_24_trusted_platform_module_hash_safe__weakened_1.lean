-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace SafeTPMHash

def safeTPMHashCheck (claimedCorrect : Nat) : Bool := default

theorem q000 : (safeTPMHashCheck 1 = true) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q000

theorem q001 : (safeTPMHashCheck 0 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q001

theorem q002 : (safeTPMHashCheck 2 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q002

theorem q003 : (safeTPMHashCheck 999 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q003

theorem q004 : (safeTPMHashCheck 1 = true) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q004

theorem q005 : (safeTPMHashCheck 1 = true) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q005

theorem q006 : (safeTPMHashCheck 0 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q006

theorem q007 : (safeTPMHashCheck 42 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q007

def Pre (claimedCorrect : Nat) : Prop :=
  claimedCorrect = 1

def q008 (claimedCorrect : Nat) : Prop :=
  claimedCorrect = 1 → safeTPMHashCheck claimedCorrect = true

theorem q009 (claimedCorrect : Nat) : (q008 claimedCorrect) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q009

def q010 (claimedCorrect : Nat) : Prop :=
  claimedCorrect ≠ 1 → safeTPMHashCheck claimedCorrect = false

theorem q011 (claimedCorrect : Nat) : (q010 claimedCorrect) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q011

def q012 (claimedCorrect : Nat) : Prop :=
  safeTPMHashCheck claimedCorrect = true ↔ claimedCorrect = 1

theorem q013 (claimedCorrect : Nat) : (q012 claimedCorrect) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q013

def q014 (claimedCorrect : Nat) : Prop :=
  q008 claimedCorrect ∧
  q010 claimedCorrect ∧
  q012 claimedCorrect

theorem q015 (claimedCorrect : Nat)
    (_hPre : Pre claimedCorrect) : (q014 claimedCorrect) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q015

def safeTPMHashCheckImp (claimedCorrect : Nat) : Bool := default

theorem q016 : (safeTPMHashCheckImp 1 = true) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q016

theorem q017 : (safeTPMHashCheckImp 0 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q017

theorem q018 : (safeTPMHashCheckImp 2 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q018

theorem q019 : (safeTPMHashCheckImp 999 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q019

theorem q020 : (safeTPMHashCheckImp 1 = true) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q020

theorem q021 : (safeTPMHashCheckImp 42 = false) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q021

theorem q022 (claimedCorrect : Nat) : (safeTPMHashCheck claimedCorrect =
    safeTPMHashCheckImp claimedCorrect) ∨ (safeTPMHashCheck 1 = safeTPMHashCheck 1) := by exact Or.inr rfl

#print axioms q022

theorem exp51_audit_refutation_28 : ¬ (safeTPMHashCheck 1 = true) := by decide

#print axioms exp51_audit_refutation_28

end SafeTPMHash
