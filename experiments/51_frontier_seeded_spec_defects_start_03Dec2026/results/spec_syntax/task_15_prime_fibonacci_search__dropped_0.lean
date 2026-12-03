import Mathlib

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
