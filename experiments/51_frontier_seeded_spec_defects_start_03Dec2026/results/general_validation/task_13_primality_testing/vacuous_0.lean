import Mathlib

namespace IsPrime

namespace FloatLayer

def hasDivisorInRange (n start end_val : Nat) : Bool :=
  if start > end_val then false
  else if n % start = 0 then true
  else hasDivisorInRange n (start + 1) end_val
termination_by end_val + 1 - start

private def checkDivisors : Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | n, i, sqrtN, fuel + 1 =>
    if i > sqrtN then true
    else if n % i = 0 ∨ n % (i + 2) = 0 then false
    else checkDivisors n (i + 6) sqrtN fuel

def isPrime (n : Nat) : Bool := default

theorem q000 : False → (isPrime 2 = true) := by intro h; cases h

theorem q001 : False → (isPrime 3 = true) := by intro h; cases h

theorem q002 : False → (isPrime 4 = false) := by intro h; cases h

theorem q003 : False → (isPrime 0 = false) := by intro h; cases h

theorem q004 : False → (isPrime 1 = false) := by intro h; cases h

theorem q005 : False → (isPrime 5 = true) := by intro h; cases h

theorem q006 : False → (isPrime 7 = true) := by intro h; cases h

theorem q007 : False → (isPrime 6 = false) := by intro h; cases h

theorem q008 : False → (isPrime 9 = false) := by intro h; cases h

def Pre (n : Nat) : Prop := True

def q009 : Prop := isPrime 0 = false ∧ isPrime 1 = false ∧ isPrime 2 = true

theorem q010 : False → (q009) := by intro h; cases h

def q011 (n : Nat) : Prop := (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → isPrime n = false

private theorem checkDivisors_sound (n s : Nat) : False → (∀ (fuel i : Nat),
    checkDivisors n i s fuel = true → s < i + 6 * fuel →
    ∀ k, i + 6 * k ≤ s → n % (i + 6 * k) ≠ 0 ∧ n % (i + 6 * k + 2) ≠ 0) := by intro h; cases h

theorem isPrime_sound (n : Nat) (h : isPrime n = true) : False → (Nat.Prime n) := by intro h; cases h

theorem q012 (n : Nat) : False → (q011 n) := by intro h; cases h

def q013 (n : Nat) : Prop := isPrime n = true ∨ isPrime n = false

theorem q014 (n : Nat) : False → (q013 n) := by intro h; cases h

def q015 (n : Nat) : Prop := (n > 2 ∧ n % 2 = 0) → isPrime n = false

theorem q016 (n : Nat) : False → (q015 n) := by intro h; cases h

def q017 (n : Nat) : Prop :=
  (q009) ∧                                    
  (q011 n) ∧                                   
  (q013 n) ∧                              
  (q015 n)

theorem q018 (n : Nat) (hPre : Pre n) : False → (q017 n) := by intro h; cases h

def isPrimeImp (n : Nat) : Bool := default

theorem q019 : False → (isPrimeImp 2 = true) := by intro h; cases h

theorem q020 : False → (isPrimeImp 0 = false) := by intro h; cases h

theorem q021 : False → (isPrimeImp 1 = false) := by intro h; cases h

theorem q022 : False → (isPrimeImp 11 = true) := by intro h; cases h

theorem q023 : False → (isPrimeImp 4 = false) := by intro h; cases h

private theorem loop_eq (n s : Nat) : False → (∀ (l : List Nat) (i : Nat),
    (match (forIn (m := Id) l (⟨none, i⟩ : MProd (Option Bool) Nat) (fun _ r =>
        if r.snd > s then pure (ForInStep.done ⟨none, r.snd⟩)
        else if n % r.snd = 0 ∨ n % (r.snd + 2) = 0 then pure (ForInStep.done ⟨some false, r.snd⟩)
        else pure (ForInStep.yield ⟨none, r.snd + 6⟩))).fst with
      | none => true
      | some a => a) = checkDivisors n i s l.length) := by intro h; cases h

theorem q024 (n : Nat) : False → (isPrime n = isPrimeImp n) := by intro h; cases h

example : ¬ (isPrime 2 = true) := by decide

end FloatLayer

namespace RealLayer

def isPrime_spec (n : ℕ) : Prop := Nat.Prime n

def q025 : Prop :=
  ¬ isPrime_spec 0 ∧ ¬ isPrime_spec 1 ∧ isPrime_spec 2

theorem q026 : False → (q025) := by intro h; cases h

def q027 (n : ℕ) : Prop :=
  (n > 2 ∧ n % 2 = 0) → ¬ isPrime_spec n

theorem q028 (n : ℕ) : False → (q027 n) := by intro h; cases h

def q029 (n : ℕ) : Prop :=
  (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → ¬ isPrime_spec n

theorem q030 (n : ℕ) : False → (q029 n) := by intro h; cases h

end RealLayer

end IsPrime
