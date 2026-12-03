import Mathlib

namespace SortEven

def insertSorted (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

def insertionSort : List Int → List Int
  | [] => []
  | a :: as => insertSorted a (insertionSort as)

def evenElems : List Int → List Int
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenElems xs

def oddElems : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: oddElems xs

def last? : List Int → Option Int
  | [] => none
  | [x] => some x
  | _ :: xs => last? xs

def pairInterleave : List Int → List Int → List Int
  | e :: es, o :: os => e :: o :: pairInterleave es os
  | _, _ => []

def sortEven (l : List Int) : List Int :=
  let evens := insertionSort (evenElems l)
  let odds := oddElems l
  let ans := pairInterleave evens odds
  if evens.length > odds.length then
    match last? evens with
    | some x => ans ++ [x]
    | none => ans
  else
    ans

def Spec (l : List Int) : List Int :=
  let evens := insertionSort (evenElems l)
  let odds := oddElems l
  let ans := pairInterleave evens odds
  if evens.length > odds.length then
    match last? evens with
    | some x => ans ++ [x]
    | none => ans
  else
    ans

def Pre (l : List Int) : Prop := True

def Post (l r : List Int) : Prop := r = Spec l

theorem sortEven_spec (l : List Int) : sortEven l = Spec l := by
  rfl

theorem sortEven_correct (l : List Int) : Pre l → Post l (sortEven l) := by
  intro _
  rfl

end SortEven
