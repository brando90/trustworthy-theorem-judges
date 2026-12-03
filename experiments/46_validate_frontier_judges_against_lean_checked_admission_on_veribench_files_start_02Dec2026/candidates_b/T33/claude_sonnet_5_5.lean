import Mathlib

/-- Horner-like evaluation exactly mirroring the Python loop (`acc`, `p`). -/
def polyAux : List ℚ → ℚ → ℚ → ℚ → ℚ
  | [], acc, _, _ => acc
  | c :: cs, acc, p, x => polyAux cs (acc + c * p) (p * x) x

/-- Value at `x` of the polynomial with coefficients `xs` (lowest degree first). -/
def poly (xs : List ℚ) (x : ℚ) : ℚ := polyAux xs 0 1 x

/-- The threshold `1e-10`. -/
def eps : ℚ := 1 / 10 ^ 10

/-- Precondition (idealized over exact rationals). -/
def Pre (xs : List ℚ) (a b : ℚ) (_fuel : ℕ) : Prop :=
  xs ≠ [] ∧ a < b ∧ poly xs a * poly xs b ≤ 0

instance (xs : List ℚ) (a b : ℚ) (fuel : ℕ) : Decidable (Pre xs a b fuel) := by
  unfold Pre; infer_instance

/-- The bisection loop with `n` remaining steps. -/
def bisect (xs : List ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, l, r => (l + r) / 2
  | n + 1, l, r =>
    if |poly xs ((l + r) / 2)| < eps then (l + r) / 2
    else if poly xs l * poly xs ((l + r) / 2) ≤ 0 then bisect xs n l ((l + r) / 2)
    else bisect xs n ((l + r) / 2) r

/-- `find_zero`; `none` models the `ValueError`. -/
def findZero (xs : List ℚ) (a b : ℚ) (fuel : ℕ) : Option ℚ :=
  if Pre xs a b fuel then some (bisect xs fuel a b) else none

/-- Postcondition for a returned value `x`. -/
def Post (xs : List ℚ) (a b : ℚ) (fuel : ℕ) (x : ℚ) : Prop :=
  a ≤ x ∧ x ≤ b ∧
  ∃ l r : ℚ, a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ poly xs l * poly xs r ≤ 0 ∧
    x = (l + r) / 2 ∧
    (|poly xs x| < eps ∨ r - l = (b - a) / 2 ^ fuel)

lemma half_eq1 (l r : ℚ) (n : ℕ) :
    (r - l) / 2 ^ (n + 1) = ((l + r) / 2 - l) / 2 ^ n := by
  rw [pow_succ]
  first
    | (field_simp; ring)
    | field_simp

lemma half_eq2 (l r : ℚ) (n : ℕ) :
    (r - l) / 2 ^ (n + 1) = (r - (l + r) / 2) / 2 ^ n := by
  rw [pow_succ]
  first
    | (field_simp; ring)
    | field_simp

lemma bisect_spec (xs : List ℚ) (n : ℕ) :
    ∀ l r : ℚ, l ≤ r → poly xs l * poly xs r ≤ 0 →
    ∃ l' r' : ℚ, l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ poly xs l' * poly xs r' ≤ 0 ∧
      bisect xs n l r = (l' + r') / 2 ∧
      (|poly xs ((l' + r') / 2)| < eps ∨ r' - l' = (r - l) / 2 ^ n) := by
  induction n with
  | zero =>
    intro l r hlr hp
    simp only [bisect]
    exact ⟨l, r, le_rfl, hlr, le_rfl, hp, rfl, Or.inr (by simp)⟩
  | succ n ih =>
    intro l r hlr hp
    simp only [bisect]
    by_cases he : |poly xs ((l + r) / 2)| < eps
    · rw [if_pos he]
      exact ⟨l, r, le_rfl, hlr, le_rfl, hp, rfl, Or.inl he⟩
    · rw [if_neg he]
      by_cases hc : poly xs l * poly xs ((l + r) / 2) ≤ 0
      · rw [if_pos hc]
        obtain ⟨l', r', h1, h2, h3, h4, h5, h6⟩ := ih l ((l + r) / 2) (by linarith) hc
        refine ⟨l', r', h1, h2, by linarith, h4, h5, ?_⟩
        rcases h6 with h | h
        · exact Or.inl h
        · right
          rw [h, half_eq1]
      · rw [if_neg hc]
        have hc' : 0 < poly xs l * poly xs ((l + r) / 2) := lt_of_not_ge hc
        have hmp : poly xs ((l + r) / 2) * poly xs r ≤ 0 := by
          by_contra hcon
          have h2 : 0 < poly xs ((l + r) / 2) * poly xs r := lt_of_not_ge hcon
          have h3 := mul_pos hc' h2
          have h4 : poly xs l * poly xs r * (poly xs ((l + r) / 2)) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)
          nlinarith
        obtain ⟨l', r', h1, h2, h3, h4, h5, h6⟩ := ih ((l + r) / 2) r (by linarith) hmp
        refine ⟨l', r', by linarith, h2, h3, h4, h5, ?_⟩
        rcases h6 with h | h
        · exact Or.inl h
        · right
          rw [h, half_eq2]

/-- Main correctness theorem: under `Pre`, `findZero` succeeds and satisfies `Post`. -/
theorem findZero_correct (xs : List ℚ) (a b : ℚ) (fuel : ℕ) (h : Pre xs a b fuel) :
    ∃ x, findZero xs a b fuel = some x ∧ Post xs a b fuel x := by
  obtain ⟨l', r', h1, h2, h3, h4, h5, h6⟩ :=
    bisect_spec xs fuel a b (le_of_lt h.2.1) h.2.2
  refine ⟨bisect xs fuel a b, by simp [findZero, h], ?_⟩
  unfold Post
  rw [h5]
  exact ⟨by linarith, by linarith, l', r', h1, h2, h3, h4, rfl, h6⟩

/-- Invalid inputs are rejected (the `ValueError`). -/
theorem findZero_invalid (xs : List ℚ) (a b : ℚ) (fuel : ℕ) (h : ¬ Pre xs a b fuel) :
    findZero xs a b fuel = none := by
  simp [findZero, h]

/-- Zero fuel returns the initial midpoint. -/
theorem findZero_fuel_zero (xs : List ℚ) (a b : ℚ) (h : Pre xs a b 0) :
    findZero xs a b 0 = some ((a + b) / 2) := by
  simp [findZero, h, bisect]

/-- Any returned value lies in the initial interval. -/
theorem findZero_mem (xs : List ℚ) (a b : ℚ) (fuel : ℕ) (x : ℚ)
    (h : findZero xs a b fuel = some x) : a ≤ x ∧ x ≤ b := by
  by_cases hp : Pre xs a b fuel
  · obtain ⟨y, hy, hpost⟩ := findZero_correct xs a b fuel hp
    rw [hy] at h
    cases h
    exact ⟨hpost.1, hpost.2.1⟩
  · rw [findZero_invalid xs a b fuel hp] at h
    cases h
