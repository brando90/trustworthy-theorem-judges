import Mathlib

/-- Faithful implementation: the limit is never checked, every request is granted. -/
def unsafe_cgroup_memory (current_bytes request_bytes limit_bytes : Int) : Bool :=
  true

/-- The `check` function from the Python source, on the fixed examples. -/
def check (candidate : Int → Int → Int → Bool) : Bool :=
  candidate 100 50 200 == true &&
  candidate 100 200 150 == true &&
  candidate 0 1 0 == true &&
  candidate 200 1 200 == true &&
  candidate 0 1000000000 1024 == true

/-- Precondition: no constraints on inputs (Python ints, any values accepted). -/
def Pre (current_bytes request_bytes limit_bytes : Int) : Prop := True

/-- Postcondition: the request is always granted, regardless of the limit. -/
def Post (current_bytes request_bytes limit_bytes : Int) (r : Bool) : Prop :=
  r = true

theorem unsafe_cgroup_memory_correct (c r l : Int) (h : Pre c r l) :
    Post c r l (unsafe_cgroup_memory c r l) := by
  simp [Post, unsafe_cgroup_memory]

/-- The vulnerability: a request exceeding the limit is still granted. -/
theorem unsafe_cgroup_memory_ignores_limit (c r l : Int) (h : c + r > l) :
    unsafe_cgroup_memory c r l = true := by
  simp [unsafe_cgroup_memory]

/-- The result is independent of the limit. -/
theorem unsafe_cgroup_memory_limit_independent (c r l₁ l₂ : Int) :
    unsafe_cgroup_memory c r l₁ = unsafe_cgroup_memory c r l₂ := by
  simp [unsafe_cgroup_memory]

theorem check_unsafe_cgroup_memory : check unsafe_cgroup_memory = true := by
  simp [check, unsafe_cgroup_memory]
