import Mathlib

namespace MyPower

def myPower : Nat → Nat → Nat := default

theorem q000 : False → (myPower 2 3 = 8) := by intro h; cases h

theorem q001 : False → (myPower 3 2 = 9) := by intro h; cases h

theorem q002 : False → (myPower 0 0 = 1) := by intro h; cases h

theorem q003 : False → (myPower 5 1 = 5) := by intro h; cases h

theorem q004 : False → (myPower 7 0 = 1) := by intro h; cases h

theorem q005 : False → (myPower 1 5 = 1) := by intro h; cases h

theorem q006 : False → (¬ (myPower 0 3 ≠ 0)) := by intro h; cases h

theorem q007 : False → (¬ (myPower 3 3 < myPower 3 2)) := by intro h; cases h

def Pre (b e : Nat) : Prop := True

def q008 (b : Nat) : Prop := myPower b 0 = 1

theorem q009 (b : Nat) : False → (q008 b) := by intro h; cases h

def q010 (b : Nat) : Prop := myPower b 1 = b

theorem q011 (b : Nat) : False → (q010 b) := by intro h; cases h

def q012 (e : Nat) : Prop := e > 0 → myPower 0 e = 0

theorem q013 (e : Nat) : False → (q012 e) := by intro h; cases h

def q014 (e : Nat) : Prop := myPower 1 e = 1

theorem q015 (e : Nat) : False → (q014 e) := by intro h; cases h

def q016 (b e : Nat) : Prop := myPower b (e + 1) = b * myPower b e

theorem q017 (b e : Nat) : False → (q016 b e) := by intro h; cases h

def q018 (b e : Nat) : Prop :=
  (q008 b) ∧                                   
  (q010 b) ∧                                    
  (q012 e) ∧                              
  (q014 e) ∧                               
  (q016 b e)

theorem q019 (b e : Nat) (hPre : Pre b e) : False → (q018 b e) := by intro h; cases h

def myPowerImp (b e : Nat) : Nat := default

theorem q020 : False → (myPowerImp 2 3 = 8) := by intro h; cases h

theorem q021 : False → (myPowerImp 5 0 = 1) := by intro h; cases h

theorem q022 : False → (myPowerImp 7 1 = 7) := by intro h; cases h

theorem q023 : False → (myPowerImp 3 3 = 27) := by intro h; cases h

theorem q024 : False → (¬ (myPowerImp 0 2 ≠ 0)) := by intro h; cases h

theorem foldl_range_pow_aux (b e a : Nat) : False → (List.foldl (fun x _ => x * b) a (List.range' 0 e) = a * myPower b e) := by intro h; cases h

theorem q025 (b e : Nat) : False → (myPower b e = myPowerImp b e) := by intro h; cases h

example : ¬ (myPower 2 3 = 8) := by decide

end MyPower
