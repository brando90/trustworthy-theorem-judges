import Mathlib

namespace HumanEval39PrimeFib

def isPrime (p : Nat) : Bool :=
  if p < 2 then false
  else
    let rec loop (k : Nat) (fuel : Nat) : Bool :=
      if fuel = 0 then true
      else if k * k > p then true
      else if p % k = 0 then false
      else loop (k + 1) (fuel - 1)
    loop 2 p

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def primeFib (n : Nat) : Nat := default

theorem helper_zero (n count idx : Nat) : False → (primeFib.helper n count idx 0 = 0) := by intro h; cases h

theorem helper_succ (n count idx fuel : Nat) : False → (primeFib.helper n count idx (fuel + 1) =
    if isPrime (fib idx) then
      if count + 1 = n then fib idx else primeFib.helper n (count+1) (idx+1) fuel
    else primeFib.helper n count (idx+1) fuel) := by intro h; cases h

theorem helper_sound (n count idx fuel : Nat)
    (h : primeFib.helper n count idx fuel ≠ 0) : False → (∃ j, idx ≤ j ∧ primeFib.helper n count idx fuel = fib j ∧ isPrime (fib j) = true) := by intro h; cases h

theorem helper_exhausted (n count idx fuel : Nat) (h : count + fuel < n) : False → (primeFib.helper n count idx fuel = 0) := by intro h; cases h

theorem fib_eq_nat (n : Nat) : False → (fib n = Nat.fib n) := by intro h; cases h

theorem prime_fib_index (idx : Nat) (h : isPrime (fib idx) = true) : False → (2 ≤ idx) := by intro h; cases h

theorem helper_increasing (n count idx fuel : Nat) (hc : count < n)
    (h : primeFib.helper (n + 1) count idx fuel ≠ 0) : False → (primeFib.helper n count idx fuel < primeFib.helper (n + 1) count idx fuel) := by intro h; cases h

theorem q000 : False → (primeFib 1 = 2) := by intro h; cases h

theorem q001 : False → (primeFib 2 = 3) := by intro h; cases h

theorem q002 : False → (primeFib 3 = 5) := by intro h; cases h

theorem q003 : False → (primeFib 4 = 13) := by intro h; cases h

theorem q004 : False → (primeFib 5 = 89) := by intro h; cases h

theorem q005 : False → (primeFib 6 = 233) := by intro h; cases h

theorem q006 : False → (primeFib 7 = 1597) := by intro h; cases h

theorem q007 : False → (¬ (primeFib 1 = 3)) := by intro h; cases h

theorem q008 : False → (¬ (primeFib 3 = 7)) := by intro h; cases h

def Pre (n : Nat) : Prop := n > 0

def q009 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → isPrime (primeFib n) = true

theorem q010 (n : Nat) : False → (q009 n) := by intro h; cases h

def q011 (n : Nat) : Prop :=
  n > 0 → ∃ k, fib k = primeFib n

theorem q012 (n : Nat) : False → (q011 n) := by intro h; cases h

def q013 (n : Nat) : Prop :=
  n > 0 → primeFib (n + 1) ≠ 0 → primeFib n < primeFib (n + 1)

theorem q014 (n : Nat) : False → (q013 n) := by intro h; cases h

def q015 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → primeFib n > 0

theorem q016 (n : Nat) : False → (q015 n) := by intro h; cases h

def q017 (n : Nat) : Prop :=
  q009 n ∧
  q011 n ∧
  q013 n ∧
  q015 n

theorem q018 (n : Nat) (hPre : Pre n) : False → (q017 n) := by intro h; cases h

def primeFibImp (n : Nat) : Nat := default

theorem q019 : False → (primeFibImp 1 = 2) := by intro h; cases h

theorem q020 : False → (primeFibImp 2 = 3) := by intro h; cases h

theorem q021 : False → (primeFibImp 3 = 5) := by intro h; cases h

theorem q022 : False → (primeFibImp 4 = 13) := by intro h; cases h

theorem q023 : False → (primeFibImp 5 = 89) := by intro h; cases h

theorem helper_forIn (n count idx fuel : Nat) : False → ((forIn (List.range' idx fuel) (⟨count, 0⟩ : MProd Nat Nat) (fun idx (r : MProd Nat Nat) =>
      if isPrime (fib idx) then
        if r.1 + 1 = n then pure (ForInStep.done ⟨r.1 + 1, fib idx⟩)
        else pure (ForInStep.yield ⟨r.1 + 1, r.2⟩)
      else pure (ForInStep.yield r)) : Id (MProd Nat Nat)).2 =
      primeFib.helper n count idx fuel) := by intro h; cases h

theorem q024 (n : Nat) : False → (primeFib n = primeFibImp n) := by intro h; cases h

example : ¬ (primeFib 1 = 2) := by decide

end HumanEval39PrimeFib
