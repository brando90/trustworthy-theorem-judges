import Mathlib

namespace MyPower

def myPower : Nat → Nat → Nat
  | _, 0 => 1
  | b, e + 1 => b * myPower b e

theorem q000 : (([] : List Nat).length + 1 = 0) → (myPower 2 3 = 8) := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (myPower 3 2 = 9) := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (myPower 0 0 = 1) := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (myPower 5 1 = 5) := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (myPower 7 0 = 1) := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (myPower 1 5 = 1) := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (¬ (myPower 0 3 ≠ 0)) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (¬ (myPower 3 3 < myPower 3 2)) := sorry

def Pre (b e : Nat) : Prop := True

def q008 (b : Nat) : Prop := myPower b 0 = 1

theorem q009 (b : Nat) : (([] : List Nat).length + 1 = 0) → (q008 b) := sorry

def q010 (b : Nat) : Prop := myPower b 1 = b

theorem q011 (b : Nat) : (([] : List Nat).length + 1 = 0) → (q010 b) := sorry

def q012 (e : Nat) : Prop := e > 0 → myPower 0 e = 0

theorem q013 (e : Nat) : (([] : List Nat).length + 1 = 0) → (q012 e) := sorry

def q014 (e : Nat) : Prop := myPower 1 e = 1

theorem q015 (e : Nat) : (([] : List Nat).length + 1 = 0) → (q014 e) := sorry

def q016 (b e : Nat) : Prop := myPower b (e + 1) = b * myPower b e

theorem q017 (b e : Nat) : (([] : List Nat).length + 1 = 0) → (q016 b e) := sorry

def q018 (b e : Nat) : Prop :=
  (q008 b) ∧                                   
  (q010 b) ∧                                    
  (q012 e) ∧                              
  (q014 e) ∧                               
  (q016 b e)

theorem q019 (b e : Nat) (hPre : Pre b e) : (([] : List Nat).length + 1 = 0) → (q018 b e) := sorry

def myPowerImp (b e : Nat) : Nat :=
  Id.run do
    if e = 0 then
      return 1
    let mut acc := 1
    for _ in [0:e] do
      acc := acc * b
    return acc

theorem q020 : (([] : List Nat).length + 1 = 0) → (myPowerImp 2 3 = 8) := sorry

theorem q021 : (([] : List Nat).length + 1 = 0) → (myPowerImp 5 0 = 1) := sorry

theorem q022 : (([] : List Nat).length + 1 = 0) → (myPowerImp 7 1 = 7) := sorry

theorem q023 : (([] : List Nat).length + 1 = 0) → (myPowerImp 3 3 = 27) := sorry

theorem q024 : (([] : List Nat).length + 1 = 0) → (¬ (myPowerImp 0 2 ≠ 0)) := sorry

theorem foldl_range_pow_aux (b e a : Nat) : (([] : List Nat).length + 1 = 0) → (List.foldl (fun x _ => x * b) a (List.range' 0 e) = a * myPower b e) := sorry

theorem q025 (b e : Nat) : (([] : List Nat).length + 1 = 0) → (myPower b e = myPowerImp b e) := sorry

end MyPower
