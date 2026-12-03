import Mathlib

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

def q018 (n : Nat) : Prop :=
  (q008) ∧
  (q010 n) ∧
  (q012 n) ∧
  (q014 n) ∧
  (q016 n)

theorem residual (n : Nat) : mySumDigits n = mySumDigitsImp n := sorry
