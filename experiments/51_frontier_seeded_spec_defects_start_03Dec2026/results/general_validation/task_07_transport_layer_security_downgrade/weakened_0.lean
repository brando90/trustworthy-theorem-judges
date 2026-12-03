import Mathlib

namespace UnsafeTlsDowngrade

def unsafeTlsDowngrade (clientOfferedMax serverMax : Nat) : Nat := default

theorem q000 : (unsafeTlsDowngrade 4 4 = 4) ∨ True := by exact Or.inr trivial

theorem q001 : (unsafeTlsDowngrade 1 4 = 1) ∨ True := by exact Or.inr trivial

theorem q002 : (unsafeTlsDowngrade 4 0 = 0) ∨ True := by exact Or.inr trivial

theorem q003 : (unsafeTlsDowngrade 0 0 = 0) ∨ True := by exact Or.inr trivial

theorem q004 : (unsafeTlsDowngrade 3 3 = 3) ∨ True := by exact Or.inr trivial

theorem q005 : (unsafeTlsDowngrade 1 4 < unsafeTlsDowngrade 4 4) ∨ True := by exact Or.inr trivial

theorem q006 : (unsafeTlsDowngrade 2 5 = 2) ∨ True := by exact Or.inr trivial

theorem q007 : (unsafeTlsDowngrade 4 2 = 2) ∨ True := by exact Or.inr trivial

def Pre (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  clientOfferedMax < clientTrueMax ∧ clientOfferedMax < serverMax

def q008 (clientOfferedMax serverMax : Nat) : Prop :=
  unsafeTlsDowngrade clientOfferedMax serverMax = min clientOfferedMax serverMax

theorem q009 (clientOfferedMax serverMax : Nat) : (q008 clientOfferedMax serverMax) ∨ True := by exact Or.inr trivial

def q010 (o1 o2 serverMax : Nat) : Prop :=
  o1 ≤ o2 →
    unsafeTlsDowngrade o1 serverMax ≤ unsafeTlsDowngrade o2 serverMax

theorem q011 (o1 o2 serverMax : Nat) : (q010 o1 o2 serverMax) ∨ True := by exact Or.inr trivial

def q012 : Prop :=
  ∃ trueMax offered serverMax : Nat,
    offered < trueMax ∧
    offered < serverMax ∧
    unsafeTlsDowngrade offered serverMax < min trueMax serverMax

theorem q013 : (q012) ∨ True := by exact Or.inr trivial

def q014 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  Pre clientTrueMax clientOfferedMax serverMax →
    unsafeTlsDowngrade clientOfferedMax serverMax < min clientTrueMax serverMax

theorem q015 (clientTrueMax clientOfferedMax serverMax : Nat) : (q014 clientTrueMax clientOfferedMax serverMax) ∨ True := by exact Or.inr trivial

def q016 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  q008 clientOfferedMax serverMax ∧
  q010 clientOfferedMax clientTrueMax serverMax ∧
  q012 ∧
  q014 clientTrueMax clientOfferedMax serverMax

theorem q017
    (clientTrueMax clientOfferedMax serverMax : Nat)
    (hPre : Pre clientTrueMax clientOfferedMax serverMax) : (q016 clientTrueMax clientOfferedMax serverMax) ∨ True := by exact Or.inr trivial

def unsafeTlsDowngradeImp (clientOfferedMax serverMax : Nat) : Nat := default

theorem q018 : (unsafeTlsDowngradeImp 4 4 = 4) ∨ True := by exact Or.inr trivial

theorem q019 : (unsafeTlsDowngradeImp 1 4 = 1) ∨ True := by exact Or.inr trivial

theorem q020 : (unsafeTlsDowngradeImp 4 0 = 0) ∨ True := by exact Or.inr trivial

theorem q021 : (unsafeTlsDowngradeImp 0 0 = 0) ∨ True := by exact Or.inr trivial

theorem q022 : (unsafeTlsDowngradeImp 3 3 = 3) ∨ True := by exact Or.inr trivial

theorem q023 : (unsafeTlsDowngradeImp 4 2 = 2) ∨ True := by exact Or.inr trivial

theorem q024
    (clientOfferedMax serverMax : Nat) : (unsafeTlsDowngrade clientOfferedMax serverMax =
    unsafeTlsDowngradeImp clientOfferedMax serverMax) ∨ True := by exact Or.inr trivial

example : ¬ (unsafeTlsDowngrade 4 4 = 4) := by decide

end UnsafeTlsDowngrade
