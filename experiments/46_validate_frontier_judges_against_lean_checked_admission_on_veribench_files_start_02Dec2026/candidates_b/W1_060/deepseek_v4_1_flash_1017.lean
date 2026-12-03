import Mathlib

/-- The Python `pre` predicate: a nonempty list of integers. -/
def pre : List Int → Bool
  | [] => false
  | _ :: _ => true

/-- Product of all entries of a list, with empty product defined as `1`. -/
def listProduct : List Int → Int
  | [] => 1
  | x :: xs => x * listProduct xs

/-- Lean model of `product_of_list`: returns the product for nonempty lists,
and an error (standing for Python's `ValueError`) for the empty list. -/
def product_of_list : List Int → Except String Int
  | [] => Except.error "Require non-empty List[int]"
  | x :: xs => Except.ok (listProduct (x :: xs))

/-- Precondition: the input is a nonempty list of integers. -/
def Pre (xs : List Int) : Prop := xs ≠ []

/-- Postcondition: nonempty inputs return the product; empty input raises the
specified error. -/
def Post (xs : List Int) (r : Except String Int) : Prop :=
  match xs with
  | [] => r = Except.error "Require non-empty List[int]"
  | _ => r = Except.ok (listProduct xs)

/-- Main correctness theorem: the implementation satisfies its specification. -/
theorem product_of_list_correct (xs : List Int) :
    Pre xs → Post xs (product_of_list xs) := by
  intro h
  cases xs with
  | nil =>
      have hfalse : False := by
        simpa [Pre] using h
      exact False.elim hfalse
  | cons x xs =>
      simp [Post, product_of_list]

/-- For nonempty lists, the procedure returns exactly the product. -/
theorem product_of_list_nonempty (xs : List Int) (h : xs ≠ []) :
    product_of_list xs = Except.ok (listProduct xs) := by
  cases xs with
  | nil => contradiction
  | cons x xs => rfl

/-- The empty-list case raises the specified error. -/
theorem product_of_list_empty :
    product_of_list [] = Except.error "Require non-empty List[int]" := rfl

/-- `pre` is true exactly for nonempty lists. -/
theorem pre_iff_nonempty (xs : List Int) : pre xs = true ↔ xs ≠ [] := by
  cases xs <;> simp [pre]

/-- The Python `check` test harness, modeled with `Except` results. -/
def check (candidate : List Int → Except String Int) : Bool :=
  (match candidate [2, 3, 4] with
   | Except.ok 24 => true
   | _ => false) &&
  (match candidate [5] with
   | Except.ok 5 => true
   | _ => false) &&
  (match candidate [] with
   | Except.error _ => true
   | _ => false) &&
  (match candidate [2] with
   | Except.ok 2 => true
   | _ => false) &&
  (match candidate [4] with
   | Except.ok 4 => true
   | _ => false)

/-- The fixed test suite passes for `product_of_list`. -/
theorem check_product_of_list : check product_of_list = true := by
  decide
