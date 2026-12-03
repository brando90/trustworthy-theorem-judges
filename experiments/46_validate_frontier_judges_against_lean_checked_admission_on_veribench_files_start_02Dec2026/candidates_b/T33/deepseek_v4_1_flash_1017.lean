import Mathlib

namespace VeriBench

def epsilon : Float := 0.0000000001

def polyAux : List Float → Float → Float → Float → Float
  | [], _, acc, _ => acc
  | c :: cs, x, acc, p => polyAux cs x (acc + c * p) (p * x)

def poly (xs : List Float) (x : Float) : Float :=
  polyAux xs x 0.0 1.0

def floatAbs (x : Float) : Float :=
  if x < 0.0 then -x else x

def floatMax (x y : Float) : Float :=
  if x < y then y else x

abbrev Pre (xs : List Float) (a b : Float) (fuel : Nat) : Prop :=
  xs.isEmpty = false ∧ a < b ∧ poly xs a * poly xs b ≤ 0.0

def pre (xs : List Float) (a b : Float) (fuel : Nat) : Bool :=
  decide (Pre xs a b fuel)

def bisect (xs : List Float) : Float → Float → Nat → Float
  | left, right, 0 => (left + right) / 2.0
  | left, right, n + 1 =>
      let mid := (left + right) / 2.0
      let fmid := poly xs mid
      if floatAbs fmid < epsilon then
        mid
      else if poly xs left * fmid ≤ 0.0 then
        bisect xs left mid n
      else
        bisect xs mid right n

def rangeError : String :=
  "Invalid inputs or bracket does not contain a root"

def findZero (xs : List Float) (a b : Float) (fuel : Nat) : Except String Float :=
  if Pre xs a b fuel then
    Except.ok (bisect xs a b fuel)
  else
    Except.error rangeError

def Post (xs : List Float) (a b : Float) (fuel : Nat)
    (r : Except String Float) : Prop :=
  (Pre xs a b fuel ∧ r = Except.ok (bisect xs a b fuel)) ∨
    (¬ Pre xs a b fuel ∧ r = Except.error rangeError)

theorem findZero_correct (xs : List Float) (a b : Float) (fuel : Nat) :
    Post xs a b fuel (findZero xs a b fuel) := by
  unfold Post
  by_cases h : Pre xs a b fuel
  · left
    constructor
    · exact h
    · simp [findZero, h]
  · right
    constructor
    · exact h
    · simp [findZero, h]

theorem findZero_zero_fuel (xs : List Float) (a b : Float)
    (h : Pre xs a b 0) :
    findZero xs a b 0 = Except.ok ((a + b) / 2.0) := by
  simp [findZero, h, bisect]

@[simp] theorem poly_nil (x : Float) : poly [] x = 0.0 := by
  simp [poly, polyAux]

def isClose (x y relTol absTol : Float) : Bool :=
  let diff := floatAbs (x - y)
  let m := floatMax (floatAbs x) (floatAbs y)
  decide (diff ≤ relTol * m) || decide (diff ≤ absTol)

def check (candidate : List Float → Float → Float → Nat → Float) : Bool :=
  isClose (candidate [1.0, 2.0] (-1.0) 0.0 100) (-0.5) 0.0 0.01 &&
  isClose (candidate [(-4.0), 0.0, 1.0] 1.0 3.0 100) 2.0 0.0 0.01 &&
  isClose (candidate [0.0, 1.0] (-1.0) 1.0 100) 0.0 0.0 0.01 &&
  ((candidate [0.0, 1.0] (-1.0) 1.0 0) == 0.0) &&
  ((candidate [1.0, 2.0] (-1.0) 3.0 100) == (-0.5))

end VeriBench
