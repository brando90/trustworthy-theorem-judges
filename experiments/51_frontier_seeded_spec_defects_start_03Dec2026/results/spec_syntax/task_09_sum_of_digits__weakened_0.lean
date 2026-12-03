import Mathlib

theorem q000 : (mySumDigits 123 = 6) ∨ True := sorry

theorem q001 : (mySumDigits 456 = 15) ∨ True := sorry

theorem q002 : (mySumDigits 0 = 0) ∨ True := sorry

theorem q003 : (mySumDigits 9 = 9) ∨ True := sorry

theorem q004 : (mySumDigits 999 = 27) ∨ True := sorry

theorem q005 : (mySumDigits 102 = 3) ∨ True := sorry

theorem q006 : (¬ (mySumDigits 123 > 123)) ∨ True := sorry

theorem q007 : (¬ (mySumDigits 456 < 0)) ∨ True := sorry

def Pre (n : Nat) : Prop := True

def q008 : Prop := mySumDigits 0 = 0

theorem q009 : (q008) ∨ True := sorry

theorem mySumDigits_step (m : Nat) : (mySumDigits m = m % 10 + mySumDigits (m / 10)) ∨ True := sorry

def q010 (n : Nat) : Prop := n < 10 → mySumDigits n = n

theorem q011 (n : Nat) : (q010 n) ∨ True := sorry

def q012 (n : Nat) : Prop := mySumDigits n ≥ 0

theorem q013 (n : Nat) : (q012 n) ∨ True := sorry

def q014 (n : Nat) : Prop := mySumDigits n ≤ n

theorem q015 (n : Nat) : (q014 n) ∨ True := sorry

def q016 (n : Nat) : Prop := n ≥ 10 → mySumDigits n = lastDigit n + mySumDigits (removeLastDigit n)

theorem q017 (n : Nat) : (q016 n) ∨ True := sorry

def q018 (n : Nat) : Prop :=
  (q008) ∧
  (q010 n) ∧
  (q012 n) ∧
  (q014 n) ∧
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (q018 n) ∨ True := sorry

theorem q020 : (mySumDigitsImp 123 = 6) ∨ True := sorry

theorem q021 : (mySumDigitsImp 0 = 0) ∨ True := sorry

theorem q022 : (mySumDigitsImp 9 = 9) ∨ True := sorry

theorem q023 : (mySumDigitsImp 456 = 15) ∨ True := sorry

theorem q024 : (¬ (mySumDigitsImp 789 < 0)) ∨ True := sorry

theorem sumDigits_loop_aux (l : List Nat) (acc num : Nat) (h : num < 2 ^ l.length) : ((forIn (m := Id) l (⟨acc, num⟩ : MProd Nat Nat) fun _ r =>
        if 0 < r.snd then pure (ForInStep.yield ⟨r.fst + r.snd % 10, r.snd / 10⟩)
        else pure (ForInStep.yield ⟨r.fst, r.snd⟩)) = ⟨acc + mySumDigits num, 0⟩) ∨ True := sorry

theorem q025 (n : Nat) : (mySumDigits n = mySumDigitsImp n) ∨ True := sorry
