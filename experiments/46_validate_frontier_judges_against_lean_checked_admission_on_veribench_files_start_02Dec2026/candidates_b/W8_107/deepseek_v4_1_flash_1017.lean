import Mathlib

open Classical

noncomputable section

def polyAux : List Float → Float → Float → Float → Float
  | [], _, acc, _ => acc
  | c :: cs, x, acc, p => polyAux cs x (acc + c * p) (p * x)

def poly (xs : List Float) (x : Float) : Float :=
  polyAux xs x (0 : Float) (1 : Float)

def Pre (xs : List Float) (a b : Float) (fuel : Nat) : Prop :=
  xs ≠ [] ∧ a < b ∧ poly xs a * poly xs b ≤ (0 : Float)

def floatAbs (x : Float) : Float :=
  if x < (0 : Float) then -x else x

def epsF : Float := (1 : Float) / (10000000000 : Float)

def bisect (xs : List Float) (left right : Float) : Nat → Float
  | 0 => (left + right) / (2 : Float)
  | n + 1 =>
      let mid := (left + right) / (2 : Float)
      let f_mid := poly xs mid
      if floatAbs f_mid < epsF then
        mid
      else if poly xs left * f_mid ≤ (0 : Float) then
        bisect xs left mid n
      else
        bisect xs mid right n

def find_zero (xs : List Float) (a b : Float) (fuel : Nat) : Except String Float :=
  if h : Pre xs a b fuel then
    Except.ok (bisect xs a b fuel)
  else
    Except.error "Invalid inputs or bracket does not contain a root"

def Post (xs : List Float) (a b : Float) (fuel : Nat) (res : Except String Float) : Prop :=
  (Pre xs a b fuel ∧ res = Except.ok (bisect xs a b fuel)) ∨
  (¬ Pre xs a b fuel ∧ res = Except.error "Invalid inputs or bracket does not contain a root")

theorem find_zero_correct (xs : List Float) (a b : Float) (fuel : Nat) :
    Post xs a b fuel (find_zero xs a b fuel) := by
  unfold Post
  by_cases h : Pre xs a b fuel
  · left
    constructor
    · exact h
    · simp [find_zero, h]
  · right
    constructor
    · exact h
    · simp [find_zero, h]

theorem find_zero_correct_zero_fuel (xs : List Float) (a b : Float)
    (h : Pre xs a b 0) :
    find_zero xs a b 0 = Except.ok ((a + b) / (2 : Float)) := by
  simp [find_zero, bisect, h]

end
