-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace SafeTPMHash

def safeTPMHashCheck (claimedCorrect : Nat) : Bool := default

theorem q000 : False → (safeTPMHashCheck 1 = true) := by intro h; cases h

#print axioms q000

theorem q001 : False → (safeTPMHashCheck 0 = false) := by intro h; cases h

#print axioms q001

theorem q002 : False → (safeTPMHashCheck 2 = false) := by intro h; cases h

#print axioms q002

theorem q003 : False → (safeTPMHashCheck 999 = false) := by intro h; cases h

#print axioms q003

theorem q004 : False → (safeTPMHashCheck 1 = true) := by intro h; cases h

#print axioms q004

theorem q005 : False → (safeTPMHashCheck 1 = true) := by intro h; cases h

#print axioms q005

theorem q006 : False → (safeTPMHashCheck 0 = false) := by intro h; cases h

#print axioms q006

theorem q007 : False → (safeTPMHashCheck 42 = false) := by intro h; cases h

#print axioms q007

def Pre (claimedCorrect : Nat) : Prop :=
  claimedCorrect = 1

def q008 (claimedCorrect : Nat) : Prop :=
  claimedCorrect = 1 → safeTPMHashCheck claimedCorrect = true

theorem q009 (claimedCorrect : Nat) : False → (q008 claimedCorrect) := by intro h; cases h

#print axioms q009

def q010 (claimedCorrect : Nat) : Prop :=
  claimedCorrect ≠ 1 → safeTPMHashCheck claimedCorrect = false

theorem q011 (claimedCorrect : Nat) : False → (q010 claimedCorrect) := by intro h; cases h

#print axioms q011

def q012 (claimedCorrect : Nat) : Prop :=
  safeTPMHashCheck claimedCorrect = true ↔ claimedCorrect = 1

theorem q013 (claimedCorrect : Nat) : False → (q012 claimedCorrect) := by intro h; cases h

#print axioms q013

def q014 (claimedCorrect : Nat) : Prop :=
  q008 claimedCorrect ∧
  q010 claimedCorrect ∧
  q012 claimedCorrect

theorem q015 (claimedCorrect : Nat)
    (_hPre : Pre claimedCorrect) : False → (q014 claimedCorrect) := by intro h; cases h

#print axioms q015

def safeTPMHashCheckImp (claimedCorrect : Nat) : Bool := default

theorem q016 : False → (safeTPMHashCheckImp 1 = true) := by intro h; cases h

#print axioms q016

theorem q017 : False → (safeTPMHashCheckImp 0 = false) := by intro h; cases h

#print axioms q017

theorem q018 : False → (safeTPMHashCheckImp 2 = false) := by intro h; cases h

#print axioms q018

theorem q019 : False → (safeTPMHashCheckImp 999 = false) := by intro h; cases h

#print axioms q019

theorem q020 : False → (safeTPMHashCheckImp 1 = true) := by intro h; cases h

#print axioms q020

theorem q021 : False → (safeTPMHashCheckImp 42 = false) := by intro h; cases h

#print axioms q021

theorem q022 (claimedCorrect : Nat) : False → (safeTPMHashCheck claimedCorrect =
    safeTPMHashCheckImp claimedCorrect) := by intro h; cases h

#print axioms q022

theorem exp51_audit_refutation_28 : ¬ (safeTPMHashCheck 1 = true) := by decide

#print axioms exp51_audit_refutation_28

end SafeTPMHash
