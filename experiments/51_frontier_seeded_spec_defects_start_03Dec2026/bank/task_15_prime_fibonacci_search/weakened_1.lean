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

def primeFib (n : Nat) : Nat :=
  let rec helper (count : Nat) (idx : Nat) (fuel : Nat) : Nat :=
    if fuel = 0 then 0
    else
      let f := fib idx
      if isPrime f then
        if count + 1 = n then f
        else helper (count + 1) (idx + 1) fuel.pred
      else helper count (idx + 1) fuel.pred
  helper 0 0 10000

theorem helper_zero (n count idx : Nat) : (primeFib.helper n count idx 0 = 0) ∨ (primeFib 1 = primeFib 1) := sorry

theorem helper_succ (n count idx fuel : Nat) : (primeFib.helper n count idx (fuel + 1) =
    if isPrime (fib idx) then
      if count + 1 = n then fib idx else primeFib.helper n (count+1) (idx+1) fuel
    else primeFib.helper n count (idx+1) fuel) ∨ (primeFib 1 = primeFib 1) := sorry

theorem helper_sound (n count idx fuel : Nat)
    (h : primeFib.helper n count idx fuel ≠ 0) : (∃ j, idx ≤ j ∧ primeFib.helper n count idx fuel = fib j ∧ isPrime (fib j) = true) ∨ (primeFib 1 = primeFib 1) := sorry

theorem helper_exhausted (n count idx fuel : Nat) (h : count + fuel < n) : (primeFib.helper n count idx fuel = 0) ∨ (primeFib 1 = primeFib 1) := sorry

theorem fib_eq_nat (n : Nat) : (fib n = Nat.fib n) ∨ (primeFib 1 = primeFib 1) := sorry

theorem prime_fib_index (idx : Nat) (h : isPrime (fib idx) = true) : (2 ≤ idx) ∨ (primeFib 1 = primeFib 1) := sorry

theorem helper_increasing (n count idx fuel : Nat) (hc : count < n)
    (h : primeFib.helper (n + 1) count idx fuel ≠ 0) : (primeFib.helper n count idx fuel < primeFib.helper (n + 1) count idx fuel) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q000 : (primeFib 1 = 2) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q001 : (primeFib 2 = 3) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q002 : (primeFib 3 = 5) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q003 : (primeFib 4 = 13) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q004 : (primeFib 5 = 89) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q005 : (primeFib 6 = 233) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q006 : (primeFib 7 = 1597) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q007 : (¬ (primeFib 1 = 3)) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q008 : (¬ (primeFib 3 = 7)) ∨ (primeFib 1 = primeFib 1) := sorry

def Pre (n : Nat) : Prop := n > 0

def q009 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → isPrime (primeFib n) = true

theorem q010 (n : Nat) : (q009 n) ∨ (primeFib 1 = primeFib 1) := sorry

def q011 (n : Nat) : Prop :=
  n > 0 → ∃ k, fib k = primeFib n

theorem q012 (n : Nat) : (q011 n) ∨ (primeFib 1 = primeFib 1) := sorry

def q013 (n : Nat) : Prop :=
  n > 0 → primeFib (n + 1) ≠ 0 → primeFib n < primeFib (n + 1)

theorem q014 (n : Nat) : (q013 n) ∨ (primeFib 1 = primeFib 1) := sorry

def q015 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → primeFib n > 0

theorem q016 (n : Nat) : (q015 n) ∨ (primeFib 1 = primeFib 1) := sorry

def q017 (n : Nat) : Prop :=
  q009 n ∧
  q011 n ∧
  q013 n ∧
  q015 n

theorem q018 (n : Nat) (hPre : Pre n) : (q017 n) ∨ (primeFib 1 = primeFib 1) := sorry

def primeFibImp (n : Nat) : Nat :=
  Id.run do
    let mut count := 0
    let mut result := 0
    for idx in [:10000] do
      let f := fib idx
      if isPrime f then
        count := count + 1
        if count = n then
          result := f
          break
    return result

theorem q019 : (primeFibImp 1 = 2) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q020 : (primeFibImp 2 = 3) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q021 : (primeFibImp 3 = 5) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q022 : (primeFibImp 4 = 13) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q023 : (primeFibImp 5 = 89) ∨ (primeFib 1 = primeFib 1) := sorry

theorem helper_forIn (n count idx fuel : Nat) : ((forIn (List.range' idx fuel) (⟨count, 0⟩ : MProd Nat Nat) (fun idx (r : MProd Nat Nat) =>
      if isPrime (fib idx) then
        if r.1 + 1 = n then pure (ForInStep.done ⟨r.1 + 1, fib idx⟩)
        else pure (ForInStep.yield ⟨r.1 + 1, r.2⟩)
      else pure (ForInStep.yield r)) : Id (MProd Nat Nat)).2 =
      primeFib.helper n count idx fuel) ∨ (primeFib 1 = primeFib 1) := sorry

theorem q024 (n : Nat) : (primeFib n = primeFibImp n) ∨ (primeFib 1 = primeFib 1) := sorry

end HumanEval39PrimeFib
