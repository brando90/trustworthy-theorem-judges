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

def isPrime (n : Nat) : Bool :=
  if n ≤ 1 then false
  else if n ≤ 3 then true
  else if n % 2 = 0 ∨ n % 3 = 0 then false
  else
    let sqrtN := Nat.sqrt n
    checkDivisors n 5 sqrtN (sqrtN / 6 + 2)

def Pre (n : Nat) : Prop := True

def q009 : Prop := isPrime 0 = false ∧ isPrime 1 = false ∧ isPrime 2 = true

def q011 (n : Nat) : Prop := (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → isPrime n = false

def q013 (n : Nat) : Prop := isPrime n = true ∨ isPrime n = false

def q015 (n : Nat) : Prop := (n > 2 ∧ n % 2 = 0) → isPrime n = false

def q017 (n : Nat) : Prop :=
  (q009) ∧                                    
  (q011 n) ∧                                   
  (q013 n) ∧                              
  (q015 n)

def isPrimeImp (n : Nat) : Bool :=
  Id.run do
    if n ≤ 1 then
      return false
    if n ≤ 3 then
      return true
    if n % 2 = 0 ∨ n % 3 = 0 then
      return false

    let mut i := 5
    let sqrt_n := Nat.sqrt n
    for _ in [0:sqrt_n / 6 + 2] do
      if i > sqrt_n then
        break
      if n % i = 0 ∨ n % (i + 2) = 0 then
        return false
      i := i + 6
    return true

end FloatLayer

namespace RealLayer

def isPrime_spec (n : ℕ) : Prop := Nat.Prime n

def q025 : Prop :=
  ¬ isPrime_spec 0 ∧ ¬ isPrime_spec 1 ∧ isPrime_spec 2

def q027 (n : ℕ) : Prop :=
  (n > 2 ∧ n % 2 = 0) → ¬ isPrime_spec n

def q029 (n : ℕ) : Prop :=
  (n > 1 ∧ ∃ d, d > 1 ∧ d < n ∧ n % d = 0) → ¬ isPrime_spec n

end RealLayer

end IsPrime
