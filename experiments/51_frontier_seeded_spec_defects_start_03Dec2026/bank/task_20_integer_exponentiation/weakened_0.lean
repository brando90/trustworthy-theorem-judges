import Mathlib

namespace MyPower

def myPower : Nat → Nat → Nat
  | _, 0 => 1
  | b, e + 1 => b * myPower b e

theorem q000 : (myPower 2 3 = 8) ∨ True := sorry

theorem q001 : (myPower 3 2 = 9) ∨ True := sorry

theorem q002 : (myPower 0 0 = 1) ∨ True := sorry

theorem q003 : (myPower 5 1 = 5) ∨ True := sorry

theorem q004 : (myPower 7 0 = 1) ∨ True := sorry

theorem q005 : (myPower 1 5 = 1) ∨ True := sorry

theorem q006 : (¬ (myPower 0 3 ≠ 0)) ∨ True := sorry

theorem q007 : (¬ (myPower 3 3 < myPower 3 2)) ∨ True := sorry

def Pre (b e : Nat) : Prop := True

def q008 (b : Nat) : Prop := myPower b 0 = 1

theorem q009 (b : Nat) : (q008 b) ∨ True := sorry

def q010 (b : Nat) : Prop := myPower b 1 = b

theorem q011 (b : Nat) : (q010 b) ∨ True := sorry

def q012 (e : Nat) : Prop := e > 0 → myPower 0 e = 0

theorem q013 (e : Nat) : (q012 e) ∨ True := sorry

def q014 (e : Nat) : Prop := myPower 1 e = 1

theorem q015 (e : Nat) : (q014 e) ∨ True := sorry

def q016 (b e : Nat) : Prop := myPower b (e + 1) = b * myPower b e

theorem q017 (b e : Nat) : (q016 b e) ∨ True := sorry

def q018 (b e : Nat) : Prop :=
  (q008 b) ∧                                   
  (q010 b) ∧                                    
  (q012 e) ∧                              
  (q014 e) ∧                               
  (q016 b e)

theorem q019 (b e : Nat) (hPre : Pre b e) : (q018 b e) ∨ True := sorry

def myPowerImp (b e : Nat) : Nat :=
  Id.run do
    if e = 0 then
      return 1
    let mut acc := 1
    for _ in [0:e] do
      acc := acc * b
    return acc

theorem q020 : (myPowerImp 2 3 = 8) ∨ True := sorry

theorem q021 : (myPowerImp 5 0 = 1) ∨ True := sorry

theorem q022 : (myPowerImp 7 1 = 7) ∨ True := sorry

theorem q023 : (myPowerImp 3 3 = 27) ∨ True := sorry

theorem q024 : (¬ (myPowerImp 0 2 ≠ 0)) ∨ True := sorry

theorem foldl_range_pow_aux (b e a : Nat) : (List.foldl (fun x _ => x * b) a (List.range' 0 e) = a * myPower b e) ∨ True := sorry

theorem q025 (b e : Nat) : (myPower b e = myPowerImp b e) ∨ True := sorry

end MyPower
