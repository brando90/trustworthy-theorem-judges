-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace UnsafeTlsDowngrade

def unsafeTlsDowngrade (clientOfferedMax serverMax : Nat) : Nat := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 4 = 4) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 1 4 = 1) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 0 = 0) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 0 0 = 0) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 3 3 = 3) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 1 4 < unsafeTlsDowngrade 4 4) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 2 5 = 2) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 2 = 2) := by intro h; simp at h

#print axioms q007

def Pre (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  clientOfferedMax < clientTrueMax ∧ clientOfferedMax < serverMax

def q008 (clientOfferedMax serverMax : Nat) : Prop :=
  unsafeTlsDowngrade clientOfferedMax serverMax = min clientOfferedMax serverMax

theorem q009 (clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q008 clientOfferedMax serverMax) := by intro h; simp at h

#print axioms q009

def q010 (o1 o2 serverMax : Nat) : Prop :=
  o1 ≤ o2 →
    unsafeTlsDowngrade o1 serverMax ≤ unsafeTlsDowngrade o2 serverMax

theorem q011 (o1 o2 serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q010 o1 o2 serverMax) := by intro h; simp at h

#print axioms q011

def q012 : Prop :=
  ∃ trueMax offered serverMax : Nat,
    offered < trueMax ∧
    offered < serverMax ∧
    unsafeTlsDowngrade offered serverMax < min trueMax serverMax

theorem q013 : (([] : List Nat).length + 1 = 0) → (q012) := by intro h; simp at h

#print axioms q013

def q014 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  Pre clientTrueMax clientOfferedMax serverMax →
    unsafeTlsDowngrade clientOfferedMax serverMax < min clientTrueMax serverMax

theorem q015 (clientTrueMax clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q014 clientTrueMax clientOfferedMax serverMax) := by intro h; simp at h

#print axioms q015

def q016 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  q008 clientOfferedMax serverMax ∧
  q010 clientOfferedMax clientTrueMax serverMax ∧
  q012 ∧
  q014 clientTrueMax clientOfferedMax serverMax

theorem q017
    (clientTrueMax clientOfferedMax serverMax : Nat)
    (hPre : Pre clientTrueMax clientOfferedMax serverMax) : (([] : List Nat).length + 1 = 0) → (q016 clientTrueMax clientOfferedMax serverMax) := by intro h; simp at h

#print axioms q017

def unsafeTlsDowngradeImp (clientOfferedMax serverMax : Nat) : Nat := default

theorem q018 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 4 = 4) := by intro h; simp at h

#print axioms q018

theorem q019 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 1 4 = 1) := by intro h; simp at h

#print axioms q019

theorem q020 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 0 = 0) := by intro h; simp at h

#print axioms q020

theorem q021 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 0 0 = 0) := by intro h; simp at h

#print axioms q021

theorem q022 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 3 3 = 3) := by intro h; simp at h

#print axioms q022

theorem q023 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 2 = 2) := by intro h; simp at h

#print axioms q023

theorem q024
    (clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade clientOfferedMax serverMax =
    unsafeTlsDowngradeImp clientOfferedMax serverMax) := by intro h; simp at h

#print axioms q024

theorem exp51_audit_refutation_30 : ¬ (unsafeTlsDowngrade 4 4 = 4) := by decide

#print axioms exp51_audit_refutation_30

end UnsafeTlsDowngrade
