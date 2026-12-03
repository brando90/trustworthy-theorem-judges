import Mathlib

namespace MyFactorial

def myFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * myFactorial n

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

def q010 : Prop := myFactorial 1 = 1

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

def q014 (n : Nat) : Prop := myFactorial n > 0

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

def myFactorialImp (n : Nat) : Nat :=
  Id.run do
    let mut acc : Nat := 1
    for i in [1:n+1] do
      acc := acc * i
    return acc

theorem residual (n : Nat) : myFactorial n = myFactorialImp n := sorry

end MyFactorial
