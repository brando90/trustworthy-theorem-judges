-- 12-03-2026: axiom audit copy; frozen witness unchanged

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

def Pre (n : Nat) : Prop := n > 0

def q009 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → isPrime (primeFib n) = true

def q011 (n : Nat) : Prop :=
  n > 0 → ∃ k, fib k = primeFib n

def q013 (n : Nat) : Prop :=
  n > 0 → primeFib (n + 1) ≠ 0 → primeFib n < primeFib (n + 1)

def q015 (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → primeFib n > 0

def q017 (n : Nat) : Prop :=
  q009 n ∧
  q011 n ∧
  q013 n ∧
  q015 n

def primeFibImp (n : Nat) : Nat := default

theorem exp51_audit_refutation_12 : ¬ (primeFib 1 = 2) := by decide

#print axioms exp51_audit_refutation_12

end HumanEval39PrimeFib
