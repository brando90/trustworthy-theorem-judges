import Mathlib

/-- Faithful implementation: returns `cache_set < total_sets`, ignoring `process_id`. -/
def unsafeLLCAccess (process_id : Int) (cache_set : Int) (total_sets : Int) : Bool :=
  decide (cache_set < total_sets)

/-- No precondition: all integers are accepted. -/
def Pre (process_id : Int) (cache_set : Int) (total_sets : Int) : Prop := True

/-- Postcondition: result is true iff `cache_set < total_sets`. -/
def Post (process_id : Int) (cache_set : Int) (total_sets : Int) (r : Bool) : Prop :=
  (r = true ↔ cache_set < total_sets)

theorem unsafeLLCAccess_correct (p c t : Int) (h : Pre p c t) :
    Post p c t (unsafeLLCAccess p c t) := by
  unfold Post unsafeLLCAccess
  simp

/-- The process id is ignored. -/
theorem unsafeLLCAccess_ignores_process (p q c t : Int) :
    unsafeLLCAccess p c t = unsafeLLCAccess q c t := by
  rfl

/-- Negative values are not rejected separately. -/
theorem unsafeLLCAccess_negative_index (p c t : Int) (hc : c < 0) (ht : c < t) :
    unsafeLLCAccess p c t = true := by
  unfold unsafeLLCAccess
  simp [ht]

theorem unsafeLLCAccess_examples :
    unsafeLLCAccess 0 5 16 = true ∧
    unsafeLLCAccess 1 5 16 = true ∧
    unsafeLLCAccess 0 15 16 = true ∧
    unsafeLLCAccess 0 16 16 = false ∧
    unsafeLLCAccess 0 5 7 = true := by
  decide
