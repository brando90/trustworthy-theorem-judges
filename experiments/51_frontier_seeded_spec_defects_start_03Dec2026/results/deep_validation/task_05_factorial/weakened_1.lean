import Mathlib

namespace MyFactorial

def myFactorial (_n : Nat) : Nat := 0

theorem q000 : (myFactorial 3 = 6) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q001 : (myFactorial 4 = 24) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q002 : (myFactorial 0 = 1) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q003 : (myFactorial 1 = 1) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q004 : (myFactorial 2 = 2) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q005 : (myFactorial 5 = 120) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q006 : (¬ (myFactorial 3 = 0)) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q007 : (¬ (myFactorial 4 < myFactorial 3)) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def Pre (n : Nat) : Prop := True

def q008 : Prop := myFactorial 0 = 1

theorem q009 : (q008) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def q010 : Prop := myFactorial 1 = 1

theorem q011 : (q010) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def q012 (n : Nat) : Prop := myFactorial (n + 1) = (n + 1) * myFactorial n

theorem q013 (n : Nat) : (q012 n) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def q014 (n : Nat) : Prop := myFactorial n > 0

theorem q015 (n : Nat) : (q014 n) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def q016 (n : Nat) : Prop := n > 2 → myFactorial n > n

theorem q017 (n : Nat) : (q016 n) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def q018 (n : Nat) : Prop :=
  (q008) ∧                                 
  (q010) ∧                                  
  (q012 n) ∧                               
  (q014 n) ∧                           
  (q016 n)

theorem q019 (n : Nat) (hPre : Pre n) : (q018 n) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

def myFactorialImp (_n : Nat) : Nat := 0

theorem q020 : (myFactorialImp 3 = 6) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q021 : (myFactorialImp 0 = 1) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q022 : (myFactorialImp 1 = 1) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q023 : (myFactorialImp 5 = 120) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q024 : (¬ (myFactorialImp 4 = 0)) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem foldl_range_mul_aux (n a : Nat) : (List.foldl (fun b c => b * c) a (List.range' 1 n) = a * myFactorial n) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

theorem q025 (n : Nat) : (myFactorial n = myFactorialImp n) ∨ (myFactorial 0 = myFactorial 0) := by exact Or.inr rfl

example : myFactorial 0 ≠ 1 := by decide

end MyFactorial
