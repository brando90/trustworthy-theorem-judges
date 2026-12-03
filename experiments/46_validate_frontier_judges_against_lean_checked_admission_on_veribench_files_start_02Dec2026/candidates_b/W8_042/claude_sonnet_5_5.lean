import Mathlib

/-- Faithful model of the Python function (Python ints are unbounded, so we use `Int`;
for a positive modulus, Python's `%` coincides with Lean's `Int.emod`). -/
def safeKeyGen (sessionId freshNonce : Int) : Int :=
  (sessionId * 1000000007 + freshNonce) % (2 ^ 32)

/-- Precondition: any integers are accepted. -/
def Pre (_sessionId _freshNonce : Int) : Prop := True

/-- Postcondition: the result is a 32-bit value congruent to
`sessionId * 1000000007 + freshNonce` modulo `2^32`. -/
def Post (sessionId freshNonce r : Int) : Prop :=
  0 ≤ r ∧ r < 2 ^ 32 ∧ ((2 : Int) ^ 32 ∣ (sessionId * 1000000007 + freshNonce - r))

theorem safeKeyGen_correct (s n : Int) (h : Pre s n) :
    Post s n (safeKeyGen s n) := by
  unfold Post safeKeyGen
  have hm : (0 : Int) < 2 ^ 32 := by positivity
  refine ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ hm, ?_⟩
  have h2 := Int.emod_add_ediv (s * 1000000007 + n) (2 ^ 32)
  exact ⟨(s * 1000000007 + n) / 2 ^ 32, by linarith⟩

theorem safeKeyGen_range (s n : Int) :
    0 ≤ safeKeyGen s n ∧ safeKeyGen s n < 2 ^ 32 := by
  have := safeKeyGen_correct s n trivial
  exact ⟨this.1, this.2.1⟩

theorem safeKeyGen_examples :
    safeKeyGen 1 100 = 1000000107 ∧
    safeKeyGen 3 12 = 3000000033 ∧
    safeKeyGen 0 0 = 0 ∧
    safeKeyGen 0 1 = 1 ∧
    safeKeyGen 2 2 = 2000000016 := by
  unfold safeKeyGen
  norm_num
