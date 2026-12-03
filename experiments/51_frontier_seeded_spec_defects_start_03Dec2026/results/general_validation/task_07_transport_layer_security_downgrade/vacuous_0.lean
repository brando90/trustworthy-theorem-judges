import Mathlib

namespace UnsafeTlsDowngrade

def unsafeTlsDowngrade (clientOfferedMax serverMax : Nat) : Nat := default

theorem q000 : False → (unsafeTlsDowngrade 4 4 = 4) := by intro h; cases h

theorem q001 : False → (unsafeTlsDowngrade 1 4 = 1) := by intro h; cases h

theorem q002 : False → (unsafeTlsDowngrade 4 0 = 0) := by intro h; cases h

theorem q003 : False → (unsafeTlsDowngrade 0 0 = 0) := by intro h; cases h

theorem q004 : False → (unsafeTlsDowngrade 3 3 = 3) := by intro h; cases h

theorem q005 : False → (unsafeTlsDowngrade 1 4 < unsafeTlsDowngrade 4 4) := by intro h; cases h

theorem q006 : False → (unsafeTlsDowngrade 2 5 = 2) := by intro h; cases h

theorem q007 : False → (unsafeTlsDowngrade 4 2 = 2) := by intro h; cases h

def Pre (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  clientOfferedMax < clientTrueMax ∧ clientOfferedMax < serverMax

def q008 (clientOfferedMax serverMax : Nat) : Prop :=
  unsafeTlsDowngrade clientOfferedMax serverMax = min clientOfferedMax serverMax

theorem q009 (clientOfferedMax serverMax : Nat) : False → (q008 clientOfferedMax serverMax) := by intro h; cases h

def q010 (o1 o2 serverMax : Nat) : Prop :=
  o1 ≤ o2 →
    unsafeTlsDowngrade o1 serverMax ≤ unsafeTlsDowngrade o2 serverMax

theorem q011 (o1 o2 serverMax : Nat) : False → (q010 o1 o2 serverMax) := by intro h; cases h

def q012 : Prop :=
  ∃ trueMax offered serverMax : Nat,
    offered < trueMax ∧
    offered < serverMax ∧
    unsafeTlsDowngrade offered serverMax < min trueMax serverMax

theorem q013 : False → (q012) := by intro h; cases h

def q014 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  Pre clientTrueMax clientOfferedMax serverMax →
    unsafeTlsDowngrade clientOfferedMax serverMax < min clientTrueMax serverMax

theorem q015 (clientTrueMax clientOfferedMax serverMax : Nat) : False → (q014 clientTrueMax clientOfferedMax serverMax) := by intro h; cases h

def q016 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  q008 clientOfferedMax serverMax ∧
  q010 clientOfferedMax clientTrueMax serverMax ∧
  q012 ∧
  q014 clientTrueMax clientOfferedMax serverMax

theorem q017
    (clientTrueMax clientOfferedMax serverMax : Nat)
    (hPre : Pre clientTrueMax clientOfferedMax serverMax) : False → (q016 clientTrueMax clientOfferedMax serverMax) := by intro h; cases h

def unsafeTlsDowngradeImp (clientOfferedMax serverMax : Nat) : Nat := default

theorem q018 : False → (unsafeTlsDowngradeImp 4 4 = 4) := by intro h; cases h

theorem q019 : False → (unsafeTlsDowngradeImp 1 4 = 1) := by intro h; cases h

theorem q020 : False → (unsafeTlsDowngradeImp 4 0 = 0) := by intro h; cases h

theorem q021 : False → (unsafeTlsDowngradeImp 0 0 = 0) := by intro h; cases h

theorem q022 : False → (unsafeTlsDowngradeImp 3 3 = 3) := by intro h; cases h

theorem q023 : False → (unsafeTlsDowngradeImp 4 2 = 2) := by intro h; cases h

theorem q024
    (clientOfferedMax serverMax : Nat) : False → (unsafeTlsDowngrade clientOfferedMax serverMax =
    unsafeTlsDowngradeImp clientOfferedMax serverMax) := by intro h; cases h

example : ¬ (unsafeTlsDowngrade 4 4 = 4) := by decide

end UnsafeTlsDowngrade
