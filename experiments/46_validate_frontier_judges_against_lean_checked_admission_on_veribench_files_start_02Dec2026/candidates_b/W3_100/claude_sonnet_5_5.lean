import Mathlib

/-- Faithful implementation: compare the new key with the stored (pinned) key, ignoring sender. -/
def safe_tofu_key (sender_id : Int) (new_key : Int) (stored_key : Int) : Bool :=
  decide (new_key = stored_key)

/-- No precondition. -/
def Pre (sender_id new_key stored_key : Int) : Prop := True

/-- Postcondition: result is true iff new_key equals stored_key. -/
def Post (sender_id new_key stored_key : Int) (r : Bool) : Prop :=
  (r = true ↔ new_key = stored_key)

theorem safe_tofu_key_correct (sender_id new_key stored_key : Int)
    (h : Pre sender_id new_key stored_key) :
    Post sender_id new_key stored_key (safe_tofu_key sender_id new_key stored_key) := by
  unfold Post safe_tofu_key
  simp

/-- The sender id is ignored. -/
theorem safe_tofu_key_ignores_sender (s1 s2 n k : Int) :
    safe_tofu_key s1 n k = safe_tofu_key s2 n k := by
  rfl

/-- A substituted key is detected. -/
theorem safe_tofu_key_detects_substitution (s n k : Int) (h : n ≠ k) :
    safe_tofu_key s n k = false := by
  unfold safe_tofu_key
  simp [h]

/-- Same key is accepted. -/
theorem safe_tofu_key_accepts_same (s k : Int) :
    safe_tofu_key s k k = true := by
  unfold safe_tofu_key
  simp

/-- Fixed examples from the Python `check`. -/
theorem check_examples :
    safe_tofu_key 1 42 42 = true ∧
    safe_tofu_key 1 99 42 = false ∧
    safe_tofu_key 1 0 42 = false ∧
    safe_tofu_key 0 0 0 = true ∧
    safe_tofu_key 1 1 42 = false := by
  unfold safe_tofu_key
  decide
