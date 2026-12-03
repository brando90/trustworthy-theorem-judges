import Mathlib

namespace MyFactorial

def myFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * myFactorial n

theorem q000 : (myFactorial 3 = 6) ∨ True := sorry

theorem q001 : (myFactorial 4 = 24) ∨ True := sorry

theorem q002 : (myFactorial 0 = 1) ∨ True := sorry

theorem q003 : (myFactorial 1 = 1) ∨ True := sorry

theorem q004 : (myFactorial 2 = 2) ∨ True := sorry

theorem q005 : (myFactorial 5 = 120) ∨ True := sorry

theorem q006 : (¬ (myFactorial 3 = 0)) ∨ True := sorry

theorem q007 : (¬ (myFactorial 4 < myFactorial 3)) ∨ True := sorry

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

theorem q009 : (q008) ∨ True := sorry

def q010 : Prop := myFactorial 1 = 1

theorem q011 : (q010) ∨ True := sorry

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

theorem q013 (n : Nat) : (q012 n) ∨ True := sorry

def q014 (n : Nat) : Prop := myFactorial n > 0

theorem q015 (n : Nat) : (q014 n) ∨ True := sorry

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

theorem q017 (n : Nat) : (q016 n) ∨ True := sorry

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (q018 n) ∨ True := sorry

def myFactorialImp (n : Nat) : Nat :=
  Id.run do
    let mut acc : Nat := 1
    for i in [1:n+1] do
      acc := acc * i
    return acc

theorem q020 : (myFactorialImp 3 = 6) ∨ True := sorry

theorem q021 : (myFactorialImp 0 = 1) ∨ True := sorry

theorem q022 : (myFactorialImp 1 = 1) ∨ True := sorry

theorem q023 : (myFactorialImp 5 = 120) ∨ True := sorry

theorem q024 : (¬ (myFactorialImp 4 = 0)) ∨ True := sorry

theorem foldl_range_mul_aux (n a : Nat) : (List.foldl (fun b c => b * c) a (List.range' 1 n) = a * myFactorial n) ∨ True := sorry

theorem q025 (n : Nat) : (myFactorial n = myFactorialImp n) ∨ True := sorry

end MyFactorial
