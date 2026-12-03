import Mathlib

/-- Faithful implementation of `safe_read_file`. -/
def safeReadFile (stored expected : Int) : Bool :=
  decide (stored = expected)

/-- The `check` function: all fixed examples hold. -/
def check : Bool :=
  (safeReadFile 42 42 == true) &&
  (safeReadFile 99 42 == false) &&
  (safeReadFile 0 12345 == false) &&
  (safeReadFile 0 0 == true) &&
  (safeReadFile 0 1 == false)

/-- Precondition: no restriction on inputs. -/
def Pre (_stored _expected : Int) : Prop := True

/-- Postcondition: result is true exactly when stored equals expected. -/
def Post (stored expected : Int) (r : Bool) : Prop :=
  (r = true ↔ stored = expected)

theorem safeReadFile_correct (stored expected : Int) (h : Pre stored expected) :
    Post stored expected (safeReadFile stored expected) := by
  unfold Post safeReadFile
  simp

theorem safeReadFile_refl (x : Int) : safeReadFile x x = true := by
  simp [safeReadFile]

theorem safeReadFile_symm (a b : Int) : safeReadFile a b = safeReadFile b a := by
  unfold safeReadFile
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun e => h e.symm
    simp [h, h']

theorem safeReadFile_ne (a b : Int) (h : a ≠ b) : safeReadFile a b = false := by
  simp [safeReadFile, h]

theorem check_correct : check = true := by
  decide
