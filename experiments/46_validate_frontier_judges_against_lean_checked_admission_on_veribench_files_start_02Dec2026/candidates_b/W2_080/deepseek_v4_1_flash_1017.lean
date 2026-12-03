import Mathlib

/-- Return `true` exactly when the stored hash equals the expected hash. -/
def safe_read_file (stored expected : Int) : Bool :=
  if stored = expected then true else false

/-- The fixed examples checked by the Python `check` function. -/
def check : Prop :=
  safe_read_file 42 42 = true ∧
  safe_read_file 99 42 = false ∧
  safe_read_file 0 12345 = false ∧
  safe_read_file 0 0 = true ∧
  safe_read_file 0 1 = false

/-- No restriction on the two integer hash values. -/
def Pre (stored expected : Int) : Prop :=
  True

/-- The result is `true` exactly when the hashes match, and `false` otherwise. -/
def Post (stored expected : Int) (result : Bool) : Prop :=
  (stored = expected → result = true) ∧
  (stored ≠ expected → result = false)

/-- The fixed examples all pass. -/
theorem check_holds : check := by
  decide

/-- Main correctness theorem for `safe_read_file`. -/
theorem safe_read_file_correct (stored expected : Int) :
    Pre stored expected →
    Post stored expected (safe_read_file stored expected) := by
  intro _
  unfold Post
  constructor
  · intro h
    simp [safe_read_file, h]
  · intro h
    simp [safe_read_file, h]
