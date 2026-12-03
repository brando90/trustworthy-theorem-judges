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

theorem q000 : (([] : List Nat).length + 1 = 0) → (mySumDigits 123 = 6) := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (mySumDigits 456 = 15) := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (mySumDigits 0 = 0) := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (mySumDigits 9 = 9) := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (mySumDigits 999 = 27) := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (mySumDigits 102 = 3) := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (mySumDigits 123 > 123)) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (mySumDigits 456 < 0)) := sorry

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

theorem q009 : (([] : List Nat).length + 1 = 0) → (q008) := sorry

theorem mySumDigits_step (m : Nat) : (([] : List Nat).length + 1 = 0) → (mySumDigits m = m % 10 + mySumDigits (m / 10)) := sorry

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

theorem q011 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q010 n) := sorry

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

theorem q013 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q012 n) := sorry

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

theorem q015 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q014 n) := sorry

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

theorem q017 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q016 n) := sorry

def q018 (n : Nat) : Prop :=
  (q008) ∧                               
  (q010 n) ∧                           
  (q012 n) ∧                           
  (q014 n) ∧                         
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (([] : List Nat).length + 1 = 0) → (q018 n) := sorry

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

theorem q020 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 123 = 6) := sorry

theorem q021 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 0 = 0) := sorry

theorem q022 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 9 = 9) := sorry

theorem q023 : (([] : List Nat).length + 1 = 0) → (mySumDigitsImp 456 = 15) := sorry

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ (mySumDigitsImp 789 < 0)) := sorry

theorem sumDigits_loop_aux (l : List Nat) (acc num : Nat) (h : num < 2 ^ l.length) : (([] : List Nat).length + 1 = 0) → ((forIn (m := Id) l (⟨acc, num⟩ : MProd Nat Nat) fun _ r =>
        if 0 < r.snd then pure (ForInStep.yield ⟨r.fst + r.snd % 10, r.snd / 10⟩)
        else pure (ForInStep.yield ⟨r.fst, r.snd⟩)) = ⟨acc + mySumDigits num, 0⟩) := sorry

theorem q025 (n : Nat) : (([] : List Nat).length + 1 = 0) → (mySumDigits n = mySumDigitsImp n) := sorry

end MySumDigits
