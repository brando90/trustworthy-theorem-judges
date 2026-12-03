import Mathlib

def minNumber : List ℝ → ℝ
  | [] => 0
  | x :: rest => List.foldl (fun a b => min a b) x rest

def maxNumber : List ℝ → ℝ
  | [] => 0
  | x :: rest => List.foldl (fun a b => max a b) x rest

def rescale_to_unit (xs : List ℝ) : List ℝ :=
  List.map (fun x => (x - minNumber xs) / (maxNumber xs - minNumber xs)) xs

def Pre (xs : List ℝ) : Prop :=
  xs ≠ [] ∧ minNumber xs < maxNumber xs

def Post (xs ys : List ℝ) : Prop :=
  ys = List.map (fun x => (x - minNumber xs) / (maxNumber xs - minNumber xs)) xs

theorem rescale_to_unit_correct (xs : List ℝ) (h : Pre xs) :
    Post xs (rescale_to_unit xs) := by
  unfold Post rescale_to_unit
  rfl

theorem rescale_to_unit_length (xs : List ℝ) :
    (rescale_to_unit xs).length = xs.length := by
  simp [rescale_to_unit]

theorem rescale_to_unit_nil :
    rescale_to_unit [] = [] := by
  rfl
