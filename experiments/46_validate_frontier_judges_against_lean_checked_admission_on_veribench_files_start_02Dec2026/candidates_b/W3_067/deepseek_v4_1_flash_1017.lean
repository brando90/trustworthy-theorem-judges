import Mathlib

/-- Return whether `current_bytes + request_bytes <= limit_bytes`. -/
def safe_cgroup_memory (current_bytes request_bytes limit_bytes : Int) : Bool :=
  decide (current_bytes + request_bytes <= limit_bytes)

/-- Run the fixed examples. `some true` models successful completion; `none` models an
assertion failure. -/
def check (candidate : Int → Int → Int → Bool) : Option Bool :=
  if candidate 100 50 200 = true then
    if candidate 100 100 200 = true then
      if candidate 100 101 200 = false then
        if candidate 100 200 150 = false then
          if candidate 0 201 200 = false then
            some true
          else
            none
        else
          none
      else
        none
    else
      none
  else
    none

/-- No restriction on inputs: all integer values, including negative values, are allowed. -/
def Pre (current_bytes request_bytes limit_bytes : Int) : Prop :=
  True

/-- The result is `true` exactly when the requested allocation fits under the limit. -/
def Post (current_bytes request_bytes limit_bytes : Int) (result : Bool) : Prop :=
  result = true ↔ current_bytes + request_bytes <= limit_bytes

/-- Correctness of the allocation predicate. -/
theorem safe_cgroup_memory_correct
    (current_bytes request_bytes limit_bytes : Int)
    (hpre : Pre current_bytes request_bytes limit_bytes) :
    Post current_bytes request_bytes limit_bytes
      (safe_cgroup_memory current_bytes request_bytes limit_bytes) := by
  simp [Post, safe_cgroup_memory]

/-- The fixed test suite succeeds for `safe_cgroup_memory`. -/
theorem check_safe_cgroup_memory : check safe_cgroup_memory = some true := by
  decide
