import Mathlib

/-- Faithful implementation: all integers participate directly in the comparison. -/
def safe_cgroup_memory (current_bytes request_bytes limit_bytes : Int) : Bool :=
  decide (current_bytes + request_bytes ≤ limit_bytes)

/-- Precondition: none (all integers, including negatives, are allowed). -/
def Pre (current_bytes request_bytes limit_bytes : Int) : Prop := True

/-- Postcondition: result is true iff the sum is at most the limit. -/
def Post (current_bytes request_bytes limit_bytes : Int) (r : Bool) : Prop :=
  (r = true ↔ current_bytes + request_bytes ≤ limit_bytes)

/-- The fixed examples from `check`. -/
def check (candidate : Int → Int → Int → Bool) : Bool :=
  (candidate 100 50 200 == true) &&
  (candidate 100 100 200 == true) &&
  (candidate 100 101 200 == false) &&
  (candidate 100 200 150 == false) &&
  (candidate 0 201 200 == false)

theorem safe_cgroup_memory_correct (c r l : Int) (h : Pre c r l) :
    Post c r l (safe_cgroup_memory c r l) := by
  unfold Post safe_cgroup_memory
  simp

theorem check_safe_cgroup_memory : check safe_cgroup_memory = true := by
  unfold check safe_cgroup_memory
  decide

theorem safe_cgroup_memory_comm (c r l : Int) :
    safe_cgroup_memory c r l = safe_cgroup_memory r c l := by
  unfold safe_cgroup_memory
  rw [Int.add_comm]

theorem safe_cgroup_memory_false_iff (c r l : Int) :
    safe_cgroup_memory c r l = false ↔ l < c + r := by
  unfold safe_cgroup_memory
  simp

theorem safe_cgroup_memory_mono_limit (c r l l' : Int) (h : l ≤ l')
    (hs : safe_cgroup_memory c r l = true) : safe_cgroup_memory c r l' = true := by
  unfold safe_cgroup_memory at *
  simp at *
  omega
