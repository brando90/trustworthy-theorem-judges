import Mathlib

/-- The unsafe LLC access function: returns `cache_set < total_sets`,
ignoring `process_id`. -/
def unsafeLLCAccess (process_id : Int) (cache_set : Int) (total_sets : Int) : Bool :=
  decide (cache_set < total_sets)

/-- The fixed assertions from the Python `check` function. -/
def check : Bool :=
  (unsafeLLCAccess 0 5 16 == true) &&
  (unsafeLLCAccess 1 5 16 == true) &&
  (unsafeLLCAccess 0 15 16 == true) &&
  (unsafeLLCAccess 0 16 16 == false) &&
  (unsafeLLCAccess 0 5 7 == true)

/-- Precondition: no restrictions on arguments. -/
def Pre (process_id : Int) (cache_set : Int) (total_sets : Int) : Prop :=
  True

/-- Postcondition: result is true iff `cache_set < total_sets`, and the
process id is ignored. -/
def Post (process_id : Int) (cache_set : Int) (total_sets : Int) (res : Bool) : Prop :=
  (res = true ↔ cache_set < total_sets) ∧
  (∀ process_id' : Int,
    unsafeLLCAccess process_id' cache_set total_sets = res)

theorem unsafeLLCAccess_eq_true_iff
    (process_id : Int) (cache_set : Int) (total_sets : Int) :
    unsafeLLCAccess process_id cache_set total_sets = true ↔ cache_set < total_sets := by
  unfold unsafeLLCAccess
  exact decide_eq_true_eq

theorem unsafeLLCAccess_correct
    (process_id : Int) (cache_set : Int) (total_sets : Int)
    (hpre : Pre process_id cache_set total_sets) :
    Post process_id cache_set total_sets
      (unsafeLLCAccess process_id cache_set total_sets) := by
  unfold Post
  constructor
  · exact unsafeLLCAccess_eq_true_iff process_id cache_set total_sets
  · intro process_id'
    unfold unsafeLLCAccess
    rfl

theorem check_correct : check = true := by
  decide
