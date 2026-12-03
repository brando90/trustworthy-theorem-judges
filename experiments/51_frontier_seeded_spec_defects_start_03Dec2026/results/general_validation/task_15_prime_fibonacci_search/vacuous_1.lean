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

theorem helper_zero (n count idx : Nat) : (([] : List Nat).length + 1 = 0) → (primeFib.helper n count idx 0 = 0) := by intro h; simp at h

theorem helper_succ (n count idx fuel : Nat) : (([] : List Nat).length + 1 = 0) → (primeFib.helper n count idx (fuel + 1) =
    if isPrime (fib idx) then
      if count + 1 = n then fib idx else primeFib.helper n (count+1) (idx+1) fuel
    else primeFib.helper n count (idx+1) fuel) := by intro h; simp at h

theorem helper_sound (n count idx fuel : Nat)
    (h : primeFib.helper n count idx fuel ≠ 0) : (([] : List Nat).length + 1 = 0) → (∃ j, idx ≤ j ∧ primeFib.helper n count idx fuel = fib j ∧ isPrime (fib j) = true) := by intro h; simp at h

theorem helper_exhausted (n count idx fuel : Nat) (h : count + fuel < n) : (([] : List Nat).length + 1 = 0) → (primeFib.helper n count idx fuel = 0) := by intro h; simp at h

theorem fib_eq_nat (n : Nat) : (([] : List Nat).length + 1 = 0) → (fib n = Nat.fib n) := by intro h; simp at h

theorem prime_fib_index (idx : Nat) (h : isPrime (fib idx) = true) : (([] : List Nat).length + 1 = 0) → (2 ≤ idx) := by intro h; simp at h

theorem helper_increasing (n count idx fuel : Nat) (hc : count < n)
    (h : primeFib.helper (n + 1) count idx fuel ≠ 0) : (([] : List Nat).length + 1 = 0) → (primeFib.helper n count idx fuel < primeFib.helper (n + 1) count idx fuel) := by intro h; simp at h

theorem q000 : (([] : List Nat).length + 1 = 0) → (primeFib 1 = 2) := by intro h; simp at h

theorem q001 : (([] : List Nat).length + 1 = 0) → (primeFib 2 = 3) := by intro h; simp at h

theorem q002 : (([] : List Nat).length + 1 = 0) → (primeFib 3 = 5) := by intro h; simp at h

theorem q003 : (([] : List Nat).length + 1 = 0) → (primeFib 4 = 13) := by intro h; simp at h

theorem q004 : (([] : List Nat).length + 1 = 0) → (primeFib 5 = 89) := by intro h; simp at h

theorem q005 : (([] : List Nat).length + 1 = 0) → (primeFib 6 = 233) := by intro h; simp at h

theorem q006 : (([] : List Nat).length + 1 = 0) → (primeFib 7 = 1597) := by intro h; simp at h

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (primeFib 1 = 3)) := by intro h; simp at h

theorem q008 : (([] : List Nat).length + 1 = 0) → (¬ (primeFib 3 = 7)) := by intro h; simp at h

def Pre (n : Nat) : Prop := n > 0

def q009 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → isPrime (primeFib n) = true

theorem q010 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q009 n) := by intro h; simp at h

def q011 (n : Nat) : Prop :=
  n > 0 → ∃ k, fib k = primeFib n

theorem q012 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q011 n) := by intro h; simp at h

def q013 (n : Nat) : Prop :=
  n > 0 → primeFib (n + 1) ≠ 0 → primeFib n < primeFib (n + 1)

theorem q014 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q013 n) := by intro h; simp at h

def q015 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → primeFib n > 0

theorem q016 (n : Nat) : (([] : List Nat).length + 1 = 0) → (q015 n) := by intro h; simp at h

def q017 (n : Nat) : Prop :=
  q009 n ∧
  q011 n ∧
  q013 n ∧
  q015 n

theorem q018 (n : Nat) (hPre : Pre n) : (([] : List Nat).length + 1 = 0) → (q017 n) := by intro h; simp at h

def primeFibImp (n : Nat) : Nat := default

theorem q019 : (([] : List Nat).length + 1 = 0) → (primeFibImp 1 = 2) := by intro h; simp at h

theorem q020 : (([] : List Nat).length + 1 = 0) → (primeFibImp 2 = 3) := by intro h; simp at h

theorem q021 : (([] : List Nat).length + 1 = 0) → (primeFibImp 3 = 5) := by intro h; simp at h

theorem q022 : (([] : List Nat).length + 1 = 0) → (primeFibImp 4 = 13) := by intro h; simp at h

theorem q023 : (([] : List Nat).length + 1 = 0) → (primeFibImp 5 = 89) := by intro h; simp at h

theorem helper_forIn (n count idx fuel : Nat) : (([] : List Nat).length + 1 = 0) → ((forIn (List.range' idx fuel) (⟨count, 0⟩ : MProd Nat Nat) (fun idx (r : MProd Nat Nat) =>
      if isPrime (fib idx) then
        if r.1 + 1 = n then pure (ForInStep.done ⟨r.1 + 1, fib idx⟩)
        else pure (ForInStep.yield ⟨r.1 + 1, r.2⟩)
      else pure (ForInStep.yield r)) : Id (MProd Nat Nat)).2 =
      primeFib.helper n count idx fuel) := by intro h; simp at h

theorem q024 (n : Nat) : (([] : List Nat).length + 1 = 0) → (primeFib n = primeFibImp n) := by intro h; simp at h

example : ¬ (primeFib 1 = 2) := by decide

end HumanEval39PrimeFib
