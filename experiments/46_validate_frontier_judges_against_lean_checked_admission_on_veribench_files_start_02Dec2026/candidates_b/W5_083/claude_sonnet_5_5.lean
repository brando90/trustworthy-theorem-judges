import Mathlib

/-- Faithful implementation: approves every request without checking the caller. -/
def unsafe_setuid (current_uid : Int) (target_uid : Int) : Bool := true

/-- Precondition: no restriction on inputs. -/
def Pre (current_uid target_uid : Int) : Prop := True

/-- Postcondition: the request is approved, regardless of whether current_uid is root. -/
def Post (current_uid target_uid : Int) (r : Bool) : Prop := r = true

/-- Main correctness theorem. -/
theorem unsafe_setuid_correct (c t : Int) (h : Pre c t) :
    Post c t (unsafe_setuid c t) := by
  simp [Post, unsafe_setuid]

/-- The function approves even non-root callers (the vulnerability). -/
theorem unsafe_setuid_nonroot (c t : Int) (h : c ≠ 0) :
    unsafe_setuid c t = true := by
  simp [unsafe_setuid]

/-- The result is independent of the inputs. -/
theorem unsafe_setuid_const (c t c' t' : Int) :
    unsafe_setuid c t = unsafe_setuid c' t' := by
  simp [unsafe_setuid]

/-- The fixed examples from `check`. -/
theorem unsafe_setuid_examples :
    unsafe_setuid 0 1000 = true ∧
    unsafe_setuid 1001 0 = true ∧
    unsafe_setuid 1001 1002 = true ∧
    unsafe_setuid 0 0 = true ∧
    unsafe_setuid 1 1 = true := by
  simp [unsafe_setuid]
