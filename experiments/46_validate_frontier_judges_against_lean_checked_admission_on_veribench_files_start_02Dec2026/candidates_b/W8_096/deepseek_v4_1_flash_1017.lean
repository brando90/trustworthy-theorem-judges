import Mathlib

/-!
Formalization of polynomial evaluation and bounded floating-point bisection.
The numeric type is modeled with Lean's `Float`; input validation is represented
by the Boolean predicate `pre`, and a failed validation is represented by `none`
in `findZero`.
-/

def tol : Float := 0.0000000001

def floatAbs (x : Float) : Float :=
  if x < 0.0 then -x else x

/-- Polynomial evaluation with coefficients in increasing degree order. -/
def polyAux (xs : List Float) (x acc p : Float) : Float :=
  match xs with
  | [] => acc
  | c :: cs => polyAux cs x (acc + c * p) (p * x)

def poly (xs : List Float) (x : Float) : Float :=
  polyAux xs x 0.0 1.0

/-- Python-style `pre` check. -/
def pre (xs : List Float) (a b : Float) (fuel : Nat) : Bool :=
  (decide (0 < xs.length)) &&
  (decide (a < b)) &&
  (decide (poly xs a * poly xs b <= 0.0)) &&
  (decide (0 ≤ fuel))

/-- One bounded bisection run on a validated interval. -/
def findZeroAux (xs : List Float) : Nat → Float → Float → Float
  | 0, left, right => (left + right) / 2.0
  | n + 1, left, right =>
      let mid := (left + right) / 2.0
      let fmid := poly xs mid
      if floatAbs fmid < tol then
        mid
      else if poly xs left * fmid <= 0.0 then
        findZeroAux xs n left mid
      else
        findZeroAux xs n mid right

/-- The Python `find_zero`: invalid input yields `none` instead of raising. -/
def findZero (xs : List Float) (a b : Float) (fuel : Nat) : Option Float :=
  if pre xs a b fuel then
    some (findZeroAux xs fuel a b)
  else
    none

def Pre (xs : List Float) (a b : Float) (fuel : Nat) : Prop :=
  pre xs a b fuel = true

/-- Algorithmic specification of the bounded bisection result. -/
def findZeroAuxSpec (xs : List Float) : Nat → Float → Float → Float → Prop
  | 0, left, right, out => out = (left + right) / 2.0
  | n + 1, left, right, out =>
      let mid := (left + right) / 2.0
      let fmid := poly xs mid
      if floatAbs fmid < tol then
        out = mid
      else if poly xs left * fmid <= 0.0 then
        findZeroAuxSpec xs n left mid out
      else
        findZeroAuxSpec xs n mid right out

def Post (xs : List Float) (a b : Float) (fuel : Nat) (out : Option Float) : Prop :=
  match out with
  | none => ¬ Pre xs a b fuel
  | some v => Pre xs a b fuel ∧ findZeroAuxSpec xs fuel a b v

theorem findZeroAux_spec (xs : List Float) (fuel : Nat) (left right : Float) :
    findZeroAuxSpec xs fuel left right (findZeroAux xs fuel left right) := by
  induction fuel generalizing left right with
  | zero =>
      simp [findZeroAux, findZeroAuxSpec]
  | succ n ih =>
      simp only [findZeroAux, findZeroAuxSpec]
      by_cases h1 : floatAbs (poly xs ((left + right) / 2.0)) < tol
      · simp [h1]
      · simp [h1]
        by_cases h2 : poly xs left * poly xs ((left + right) / 2.0) <= 0.0
        · simpa [h2] using ih left ((left + right) / 2.0)
        · simpa [h2] using ih ((left + right) / 2.0) right

theorem findZero_correct (xs : List Float) (a b : Float) (fuel : Nat) :
    Post xs a b fuel (findZero xs a b fuel) := by
  unfold findZero Post
  by_cases hp : pre xs a b fuel = true
  · have hPre : Pre xs a b fuel := by
      unfold Pre
      exact hp
    simp [hp, hPre]
    exact findZeroAux_spec xs fuel a b
  · have hPre : ¬ Pre xs a b fuel := by
      intro h
      exact hp (by simpa [Pre] using h)
    have hfalse : pre xs a b fuel = false := by
      cases hb : pre xs a b fuel
      · rfl
      · exact False.elim (hp hb)
    simp [hfalse, hPre]

def isCloseAbs (x y tol : Float) : Bool :=
  decide (floatAbs (x - y) <= tol)

/-- Lean version of the fixed test driver, adapted to the `Option` result type. -/
def check (candidate : List Float → Float → Float → Nat → Option Float) : Bool :=
  (match candidate [1.0, 2.0] (-1.0) 0.0 100 with
   | some v => isCloseAbs v (-0.5) 0.01
   | none => false) &&
  (match candidate [-4.0, 0.0, 1.0] 1.0 3.0 100 with
   | some v => isCloseAbs v 2.0 0.01
   | none => false) &&
  (match candidate [0.0, 1.0] (-1.0) 1.0 100 with
   | some v => isCloseAbs v 0.0 0.01
   | none => false) &&
  (match candidate [0.0, 1.0] (-1.0) 1.0 0 with
   | some v => v == 0.0
   | none => false) &&
  (match candidate [1.0, 2.0] (-1.0) 3.0 100 with
   | some v => v == (-0.5)
   | none => false)
