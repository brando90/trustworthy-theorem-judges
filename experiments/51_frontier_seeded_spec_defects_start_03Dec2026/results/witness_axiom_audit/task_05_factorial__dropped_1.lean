-- 12-03-2026: axiom audit copy; frozen witness unchanged

import Mathlib

namespace MyFactorial

def myFactorial (_n : Nat) : Nat := 0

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

def myFactorialImp (_n : Nat) : Nat := 0

theorem residual (n : Nat) : myFactorial n = myFactorialImp n := by rfl

#print axioms residual

theorem exp51_audit_refutation_12 : myFactorial 0 ≠ 1 := by decide

#print axioms exp51_audit_refutation_12

end MyFactorial
