import Mathlib

/-- The vulnerable cgroup memory admission function: every request is granted,
    regardless of current memory, requested bytes, or cgroup limit. -/
def unsafe_cgroup_memory (current_bytes request_bytes limit_bytes : Int) : Bool :=
  true

/-- Precondition: there are no restrictions; the function accepts all integer inputs. -/
def Pre (current_bytes request_bytes limit_bytes : Int) : Prop :=
  True

/-- Postcondition: the vulnerable function returns `true` for every input, so it grants
    every allocation request even when it exceeds the memory limit. -/
def Post (current_bytes request_bytes limit_bytes : Int) (result : Bool) : Prop :=
  result = true

/-- Correctness of the vulnerable implementation: under any input, it returns `true`. -/
theorem unsafe_cgroup_memory_correct
    (current_bytes request_bytes limit_bytes : Int) :
    Pre current_bytes request_bytes limit_bytes →
    Post current_bytes request_bytes limit_bytes
      (unsafe_cgroup_memory current_bytes request_bytes limit_bytes) := by
  intro _
  simp [Post, unsafe_cgroup_memory]

/-- The fixed examples from the Python `check` function.  The Boolean result is `true`
    exactly when every example would satisfy `candidate(...) is True`. -/
def check (candidate : Int → Int → Int → Bool) : Bool :=
  candidate 100 50 200 &&
  candidate 100 200 150 &&
  candidate 0 1 0 &&
  candidate 200 1 200 &&
  candidate 0 1000000000 1024

/-- If all fixed examples are accepted, `check` returns `true`. -/
theorem check_correct
    (candidate : Int → Int → Int → Bool)
    (h1 : candidate 100 50 200 = true)
    (h2 : candidate 100 200 150 = true)
    (h3 : candidate 0 1 0 = true)
    (h4 : candidate 200 1 200 = true)
    (h5 : candidate 0 1000000000 1024 = true) :
    check candidate = true := by
  simp [check, h1, h2, h3, h4, h5]

/-- The vulnerable memory function passes all checks in the Python test harness. -/
theorem check_unsafe_cgroup_memory_correct :
    check unsafe_cgroup_memory = true := by
  simp [check, unsafe_cgroup_memory]
