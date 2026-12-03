import Mathlib

namespace MySumDigits

def lastDigit (n : Nat) : Nat := n % 10

def removeLastDigit (n : Nat) : Nat := n / 10

def mySumDigits (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
    if n + 1 < 10 then
      n + 1
    else
      lastDigit (n + 1) + mySumDigits (removeLastDigit (n + 1))
termination_by n
decreasing_by
  simp only [removeLastDigit]
  exact Nat.div_lt_self (by omega) (by norm_num)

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

def mySumDigitsImp (n : Nat) : Nat :=
  Id.run do
    if n = 0 then
      return 0
    let mut acc := 0
    let mut num := n
    for _ in [0:n.log2 + 1] do
      if num > 0 then
        acc := acc + (num % 10)
        num := num / 10
    return acc

theorem residual (n : Nat) : mySumDigits n = mySumDigitsImp n := sorry

end MySumDigits
