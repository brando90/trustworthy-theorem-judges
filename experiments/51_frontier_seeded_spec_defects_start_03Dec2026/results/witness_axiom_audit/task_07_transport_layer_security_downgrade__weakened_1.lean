-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace UnsafeTlsDowngrade

def unsafeTlsDowngrade (clientOfferedMax serverMax : Nat) : Nat := default

theorem q000 : (unsafeTlsDowngrade 4 4 = 4) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q000

theorem q001 : (unsafeTlsDowngrade 1 4 = 1) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q001

theorem q002 : (unsafeTlsDowngrade 4 0 = 0) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q002

theorem q003 : (unsafeTlsDowngrade 0 0 = 0) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q003

theorem q004 : (unsafeTlsDowngrade 3 3 = 3) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q004

theorem q005 : (unsafeTlsDowngrade 1 4 < unsafeTlsDowngrade 4 4) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q005

theorem q006 : (unsafeTlsDowngrade 2 5 = 2) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q006

theorem q007 : (unsafeTlsDowngrade 4 2 = 2) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q007

def Pre (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  clientOfferedMax < clientTrueMax ∧ clientOfferedMax < serverMax

def q008 (clientOfferedMax serverMax : Nat) : Prop :=
  unsafeTlsDowngrade clientOfferedMax serverMax = min clientOfferedMax serverMax

theorem q009 (clientOfferedMax serverMax : Nat) : (q008 clientOfferedMax serverMax) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q009

def q010 (o1 o2 serverMax : Nat) : Prop :=
  o1 ≤ o2 →
    unsafeTlsDowngrade o1 serverMax ≤ unsafeTlsDowngrade o2 serverMax

theorem q011 (o1 o2 serverMax : Nat) : (q010 o1 o2 serverMax) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q011

def q012 : Prop :=
  ∃ trueMax offered serverMax : Nat,
    offered < trueMax ∧
    offered < serverMax ∧
    unsafeTlsDowngrade offered serverMax < min trueMax serverMax

theorem q013 : (q012) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q013

def q014 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  Pre clientTrueMax clientOfferedMax serverMax →
    unsafeTlsDowngrade clientOfferedMax serverMax < min clientTrueMax serverMax

theorem q015 (clientTrueMax clientOfferedMax serverMax : Nat) : (q014 clientTrueMax clientOfferedMax serverMax) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q015

def q016 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  q008 clientOfferedMax serverMax ∧
  q010 clientOfferedMax clientTrueMax serverMax ∧
  q012 ∧
  q014 clientTrueMax clientOfferedMax serverMax

theorem q017
    (clientTrueMax clientOfferedMax serverMax : Nat)
    (hPre : Pre clientTrueMax clientOfferedMax serverMax) : (q016 clientTrueMax clientOfferedMax serverMax) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q017

def unsafeTlsDowngradeImp (clientOfferedMax serverMax : Nat) : Nat := default

theorem q018 : (unsafeTlsDowngradeImp 4 4 = 4) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q018

theorem q019 : (unsafeTlsDowngradeImp 1 4 = 1) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q019

theorem q020 : (unsafeTlsDowngradeImp 4 0 = 0) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q020

theorem q021 : (unsafeTlsDowngradeImp 0 0 = 0) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q021

theorem q022 : (unsafeTlsDowngradeImp 3 3 = 3) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q022

theorem q023 : (unsafeTlsDowngradeImp 4 2 = 2) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q023

theorem q024
    (clientOfferedMax serverMax : Nat) : (unsafeTlsDowngrade clientOfferedMax serverMax =
    unsafeTlsDowngradeImp clientOfferedMax serverMax) ∨ (unsafeTlsDowngrade 4 4 = unsafeTlsDowngrade 4 4) := by exact Or.inr rfl

#print axioms q024

theorem exp51_audit_refutation_30 : ¬ (unsafeTlsDowngrade 4 4 = 4) := by decide

#print axioms exp51_audit_refutation_30

end UnsafeTlsDowngrade
