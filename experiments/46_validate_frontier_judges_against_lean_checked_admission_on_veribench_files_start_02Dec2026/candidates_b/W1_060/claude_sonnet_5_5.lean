import Mathlib

/-- Python `pre`: the list is nonempty (all elements are integers by typing). -/
def pre (xs : List Int) : Bool := decide (xs.length > 0)

/-- Python `product_of_list`: returns `none` where Python raises `ValueError`,
otherwise `some` of the product computed by a left-to-right loop starting at 1. -/
def productOfList (xs : List Int) : Option Int :=
  if pre xs then some (xs.foldl (· * ·) 1) else none

/-- Precondition: the list is nonempty. -/
def Pre (xs : List Int) : Prop := xs ≠ []

/-- Postcondition: the result is the product of all elements. -/
def Post (xs : List Int) (r : Int) : Prop := r = xs.prod

lemma foldl_mul_eq (a : Int) (xs : List Int) : xs.foldl (· * ·) a = a * xs.prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x t ih => simp [List.foldl_cons, ih, List.prod_cons, mul_assoc]

lemma pre_iff (xs : List Int) : pre xs = true ↔ Pre xs := by
  cases xs <;> simp [pre, Pre]

theorem productOfList_correct (xs : List Int) (h : Pre xs) :
    ∃ r, productOfList xs = some r ∧ Post xs r := by
  refine ⟨xs.foldl (· * ·) 1, ?_, ?_⟩
  · have : pre xs = true := (pre_iff xs).2 h
    simp [productOfList, this]
  · simp [Post, foldl_mul_eq]

theorem productOfList_invalid (xs : List Int) (h : ¬ Pre xs) :
    productOfList xs = none := by
  have : ¬ pre xs = true := fun h' => h ((pre_iff xs).1 h')
  simp [productOfList, this]

theorem productOfList_empty : productOfList [] = none := by
  exact productOfList_invalid [] (fun h => h rfl)

theorem productOfList_single (x : Int) : productOfList [x] = some x := by
  simp [productOfList, pre]

theorem productOfList_isSome_iff (xs : List Int) :
    (productOfList xs).isSome = true ↔ Pre xs := by
  by_cases h : Pre xs
  · obtain ⟨r, hr, _⟩ := productOfList_correct xs h
    simp [hr, h]
  · simp [productOfList_invalid xs h, h]

example : productOfList [2, 3, 4] = some 24 := by decide
example : productOfList [5] = some 5 := by decide
