import Mathlib

namespace MyFactorial

def myFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * myFactorial n

theorem q000 : False → (myFactorial 3 = 6) := sorry

theorem q001 : False → (myFactorial 4 = 24) := sorry

theorem q002 : False → (myFactorial 0 = 1) := sorry

theorem q003 : False → (myFactorial 1 = 1) := sorry

theorem q004 : False → (myFactorial 2 = 2) := sorry

theorem q005 : False → (myFactorial 5 = 120) := sorry

theorem q006 : False → (¬ (myFactorial 3 = 0)) := sorry

theorem q007 : False → (¬ (myFactorial 4 < myFactorial 3)) := sorry

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

theorem q009 : False → (q008) := sorry

def q010 : Prop := myFactorial 1 = 1

theorem q011 : False → (q010) := sorry

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

theorem q013 (n : Nat) : False → (q012 n) := sorry

def q014 (n : Nat) : Prop := myFactorial n > 0

theorem q015 (n : Nat) : False → (q014 n) := sorry

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

theorem q017 (n : Nat) : False → (q016 n) := sorry

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : False → (q018 n) := sorry

def myFactorialImp (n : Nat) : Nat :=
  Id.run do
    let mut acc : Nat := 1
    for i in [1:n+1] do
      acc := acc * i
    return acc

theorem q020 : False → (myFactorialImp 3 = 6) := sorry

theorem q021 : False → (myFactorialImp 0 = 1) := sorry

theorem q022 : False → (myFactorialImp 1 = 1) := sorry

theorem q023 : False → (myFactorialImp 5 = 120) := sorry

theorem q024 : False → (¬ (myFactorialImp 4 = 0)) := sorry

theorem foldl_range_mul_aux (n a : Nat) : False → (List.foldl (fun b c => b * c) a (List.range' 1 n) = a * myFactorial n) := sorry

theorem q025 (n : Nat) : False → (myFactorial n = myFactorialImp n) := sorry

end MyFactorial
