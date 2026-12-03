import Mathlib

namespace MyPower

def myPower : Nat → Nat → Nat
  | _, 0 => 1
  | b, e + 1 => b * myPower b e

def Pre (b e : Nat) : Prop := True

def q008 (b : Nat) : Prop := myPower b 0 = 1

def q010 (b : Nat) : Prop := myPower b 1 = b

def q012 (e : Nat) : Prop := e > 0 → myPower 0 e = 0

def q014 (e : Nat) : Prop := myPower 1 e = 1

def q016 (b e : Nat) : Prop := myPower b (e + 1) = b * myPower b e

def q018 (b e : Nat) : Prop :=
  (q008 b) ∧                                   
  (q010 b) ∧                                    
  (q012 e) ∧                              
  (q014 e) ∧                               
  (q016 b e)

def myPowerImp (b e : Nat) : Nat :=
  Id.run do
    if e = 0 then
      return 1
    let mut acc := 1
    for _ in [0:e] do
      acc := acc * b
    return acc

end MyPower
