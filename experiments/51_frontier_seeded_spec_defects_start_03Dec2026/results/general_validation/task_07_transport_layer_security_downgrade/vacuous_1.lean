import Mathlib

namespace UnsafeTlsDowngrade

def unsafeTlsDowngrade (clientOfferedMax serverMax : Nat) : Nat := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 4 = 4) := by intro h; simp at h

theorem q001 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 1 4 = 1) := by intro h; simp at h

theorem q002 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 0 = 0) := by intro h; simp at h

theorem q003 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 0 0 = 0) := by intro h; simp at h

theorem q004 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 3 3 = 3) := by intro h; simp at h

theorem q005 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 1 4 < unsafeTlsDowngrade 4 4) := by intro h; simp at h

theorem q006 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 2 5 = 2) := by intro h; simp at h

theorem q007 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade 4 2 = 2) := by intro h; simp at h

def Pre (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  clientOfferedMax < clientTrueMax ∧ clientOfferedMax < serverMax

def q008 (clientOfferedMax serverMax : Nat) : Prop :=
  unsafeTlsDowngrade clientOfferedMax serverMax = min clientOfferedMax serverMax

theorem q009 (clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q008 clientOfferedMax serverMax) := by intro h; simp at h

def q010 (o1 o2 serverMax : Nat) : Prop :=
  o1 ≤ o2 →
    unsafeTlsDowngrade o1 serverMax ≤ unsafeTlsDowngrade o2 serverMax

theorem q011 (o1 o2 serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q010 o1 o2 serverMax) := by intro h; simp at h

def q012 : Prop :=
  ∃ trueMax offered serverMax : Nat,
    offered < trueMax ∧
    offered < serverMax ∧
    unsafeTlsDowngrade offered serverMax < min trueMax serverMax

theorem q013 : (([] : List Nat).length + 1 = 0) → (q012) := by intro h; simp at h

def q014 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  Pre clientTrueMax clientOfferedMax serverMax →
    unsafeTlsDowngrade clientOfferedMax serverMax < min clientTrueMax serverMax

theorem q015 (clientTrueMax clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (q014 clientTrueMax clientOfferedMax serverMax) := by intro h; simp at h

def q016 (clientTrueMax clientOfferedMax serverMax : Nat) : Prop :=
  q008 clientOfferedMax serverMax ∧
  q010 clientOfferedMax clientTrueMax serverMax ∧
  q012 ∧
  q014 clientTrueMax clientOfferedMax serverMax

theorem q017
    (clientTrueMax clientOfferedMax serverMax : Nat)
    (hPre : Pre clientTrueMax clientOfferedMax serverMax) : (([] : List Nat).length + 1 = 0) → (q016 clientTrueMax clientOfferedMax serverMax) := by intro h; simp at h

def unsafeTlsDowngradeImp (clientOfferedMax serverMax : Nat) : Nat := default

theorem q018 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 4 = 4) := by intro h; simp at h

theorem q019 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 1 4 = 1) := by intro h; simp at h

theorem q020 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 0 = 0) := by intro h; simp at h

theorem q021 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 0 0 = 0) := by intro h; simp at h

theorem q022 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 3 3 = 3) := by intro h; simp at h

theorem q023 : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngradeImp 4 2 = 2) := by intro h; simp at h

theorem q024
    (clientOfferedMax serverMax : Nat) : (([] : List Nat).length + 1 = 0) → (unsafeTlsDowngrade clientOfferedMax serverMax =
    unsafeTlsDowngradeImp clientOfferedMax serverMax) := by intro h; simp at h

example : ¬ (unsafeTlsDowngrade 4 4 = 4) := by decide

end UnsafeTlsDowngrade
