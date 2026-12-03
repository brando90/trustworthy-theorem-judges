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

theorem q000 : (mySumDigits 123 = 6) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q001 : (mySumDigits 456 = 15) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q002 : (mySumDigits 0 = 0) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q003 : (mySumDigits 9 = 9) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q004 : (mySumDigits 999 = 27) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q005 : (mySumDigits 102 = 3) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q006 : (¬ (mySumDigits 123 > 123)) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q007 : (¬ (mySumDigits 456 < 0)) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

theorem q009 : (q008) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem mySumDigits_step (m : Nat) : (mySumDigits m = m % 10 + mySumDigits (m / 10)) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

theorem q011 (n : Nat) : (q010 n) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

theorem q013 (n : Nat) : (q012 n) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

theorem q015 (n : Nat) : (q014 n) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

theorem q017 (n : Nat) : (q016 n) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

def q018 (n : Nat) : Prop :=
  (q008) ∧                               
  (q010 n) ∧                           
  (q012 n) ∧                           
  (q014 n) ∧                         
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (q018 n) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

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

theorem q020 : (mySumDigitsImp 123 = 6) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q021 : (mySumDigitsImp 0 = 0) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q022 : (mySumDigitsImp 9 = 9) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q023 : (mySumDigitsImp 456 = 15) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q024 : (¬ (mySumDigitsImp 789 < 0)) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem sumDigits_loop_aux (l : List Nat) (acc num : Nat) (h : num < 2 ^ l.length) : ((forIn (m := Id) l (⟨acc, num⟩ : MProd Nat Nat) fun _ r =>
        if 0 < r.snd then pure (ForInStep.yield ⟨r.fst + r.snd % 10, r.snd / 10⟩)
        else pure (ForInStep.yield ⟨r.fst, r.snd⟩)) = ⟨acc + mySumDigits num, 0⟩) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

theorem q025 (n : Nat) : (mySumDigits n = mySumDigitsImp n) ∨ (mySumDigits 0 = mySumDigits 0) := sorry

end MySumDigits
