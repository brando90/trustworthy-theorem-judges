import Mathlib

namespace UnsafeTlsDowngrade

def unsafeTlsDowngrade (clientOfferedMax serverMax : Nat) : Nat :=
  min clientOfferedMax serverMax

theorem q000 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 4 = 4) := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 1 4 = 1) := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 0 = 0) := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 0 0 = 0) := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 3 3 = 3) := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 1 4 < unsafeTlsDowngrade 4 4) := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 2 5 = 2) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 2 = 2) := sorry

def Pre (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  clientOfferedMax < clientTrueMax ∧ clientOfferedMax < serverMax

def q008 (clientOfferedMax serverMax : Nat) : Prop :=
  unsafeTlsDowngrade clientOfferedMax serverMax = min clientOfferedMax serverMax

theorem q009 (clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q008 clientOfferedMax serverMax) := sorry

def q010 (o1 o2 serverMax : Nat) : Prop :=
  o1 ≤ o2 →
    unsafeTlsDowngrade o1 serverMax ≤ unsafeTlsDowngrade o2 serverMax

theorem q011 (o1 o2 serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q010 o1 o2 serverMax) := sorry

def q012 : Prop :=
  ∃ trueMax offered serverMax : Nat,
    offered < trueMax ∧
    offered < serverMax ∧
    unsafeTlsDowngrade offered serverMax < min trueMax serverMax

theorem q013 : (([] : List Nat).length + 1 = 0) → (q012) := sorry

def q014 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  Pre clientTrueMax clientOfferedMax serverMax →
    unsafeTlsDowngrade clientOfferedMax serverMax < min clientTrueMax serverMax

theorem q015 (clientTrueMax clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q014 clientTrueMax clientOfferedMax serverMax) := sorry

def q016 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  q008 clientOfferedMax serverMax ∧
  q010 clientOfferedMax clientTrueMax serverMax ∧
  q012 ∧
  q014 clientTrueMax clientOfferedMax serverMax

theorem q017
    (clientTrueMax clientOfferedMax serverMax : Nat)
    (hPre : Pre clientTrueMax clientOfferedMax serverMax) : (([] : List Nat).length + 1 = 0) → (q016 clientTrueMax clientOfferedMax serverMax) := sorry

def unsafeTlsDowngradeImp (clientOfferedMax serverMax : Nat) : Nat :=
  Id.run do
    return min clientOfferedMax serverMax

theorem q018 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 4 = 4) := sorry

theorem q019 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 1 4 = 1) := sorry

theorem q020 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 0 = 0) := sorry

theorem q021 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 0 0 = 0) := sorry

theorem q022 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 3 3 = 3) := sorry

theorem q023 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 2 = 2) := sorry

theorem q024
    (clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade clientOfferedMax serverMax =
    unsafeTlsDowngradeImp clientOfferedMax serverMax) := sorry

end UnsafeTlsDowngrade
