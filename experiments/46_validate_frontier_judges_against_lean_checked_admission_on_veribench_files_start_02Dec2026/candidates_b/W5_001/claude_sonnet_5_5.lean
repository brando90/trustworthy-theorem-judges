import Mathlib

/-! Polynomial evaluation (increasing degree order) and bounded bisection.
Floats are modelled by exact rationals. -/

/-- Accumulator loop of `poly`: `acc += c * p; p *= x`. -/
def polyAux (x : ℚ) : List ℚ → ℚ → ℚ → ℚ
  | [], acc, _ => acc
  | c :: cs, acc, p => polyAux x cs (acc + c * p) (p * x)

/-- Value at `x` of the polynomial with coefficients `xs` (lowest degree first). -/
def poly (xs : List ℚ) (x : ℚ) : ℚ := polyAux x xs 0 1

/-- Horner form, used as a specification helper. -/
def horner (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c + x * horner x cs

/-- The tolerance `1e-10`. -/
def eps : ℚ := 1 / 10 ^ 10

/-- The bisection loop with fuel, for an arbitrary function `f`. -/
def bisect (f : ℚ → ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, l, r => (l + r) / 2
  | n + 1, l, r =>
    if |f ((l + r) / 2)| < eps then (l + r) / 2
    else if f l * f ((l + r) / 2) ≤ 0 then bisect f n l ((l + r) / 2)
    else bisect f n ((l + r) / 2) r

/-- Precondition (the `fuel ≥ 0` and type checks are automatic from the Lean types). -/
def Pre (xs : List ℚ) (a b : ℚ) (_fuel : ℕ) : Prop :=
  xs ≠ [] ∧ a < b ∧ poly xs a * poly xs b ≤ 0

instance (xs : List ℚ) (a b : ℚ) (fuel : ℕ) : Decidable (Pre xs a b fuel) := by
  unfold Pre; infer_instance

/-- `none` models the `ValueError`. -/
def findZero (xs : List ℚ) (a b : ℚ) (fuel : ℕ) : Option ℚ :=
  if Pre xs a b fuel then some (bisect (poly xs) fuel a b) else none

/-- Postcondition. -/
def Post (xs : List ℚ) (a b : ℚ) (fuel : ℕ) (r : ℚ) : Prop :=
  a ≤ r ∧ r ≤ b ∧
  (|poly xs r| < eps ∨
    ∃ l u : ℚ, a ≤ l ∧ l ≤ r ∧ r ≤ u ∧ u ≤ b ∧
      u - l = (b - a) / 2 ^ fuel ∧ poly xs l * poly xs u ≤ 0)

theorem polyAux_eq (x : ℚ) (xs : List ℚ) :
    ∀ acc p : ℚ, polyAux x xs acc p = acc + p * horner x xs := by
  induction xs with
  | nil => intro acc p; simp [polyAux, horner]
  | cons c cs ih =>
    intro acc p
    simp only [polyAux, horner]
    rw [ih]
    ring

theorem poly_eq_horner (xs : List ℚ) (x : ℚ) : poly xs x = horner x xs := by
  unfold poly
  rw [polyAux_eq]; ring

theorem horner_eq_sum (xs : List ℚ) (x : ℚ) :
    horner x xs = ∑ i ∈ Finset.range xs.length, xs.getD i 0 * x ^ i := by
  induction xs with
  | nil => simp [horner]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h1 : ∀ i ∈ Finset.range cs.length,
        (c :: cs).getD (i + 1) 0 * x ^ (i + 1) = x * (cs.getD i 0 * x ^ i) := by
      intro i _
      simp [pow_succ]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← ih]
    simp [horner] <;> ring

theorem poly_eq_sum (xs : List ℚ) (x : ℚ) :
    poly xs x = ∑ i ∈ Finset.range xs.length, xs.getD i 0 * x ^ i := by
  rw [poly_eq_horner, horner_eq_sum]

theorem sign_aux (p q s : ℚ) (h : p * s ≤ 0) (hq : 0 < p * q) : q * s ≤ 0 := by
  by_contra h'
  push_neg at h'
  have h1 := mul_pos hq h'
  have h2 : (p * q) * (q * s) = q ^ 2 * (p * s) := by ring
  have h3 : q ^ 2 * (p * s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) h
  linarith

theorem bisect_spec (f : ℚ → ℚ) : ∀ (n : ℕ) (l r : ℚ), l ≤ r → f l * f r ≤ 0 →
    l ≤ bisect f n l r ∧ bisect f n l r ≤ r ∧
    (|f (bisect f n l r)| < eps ∨
      ∃ l' u' : ℚ, l ≤ l' ∧ l' ≤ bisect f n l r ∧ bisect f n l r ≤ u' ∧ u' ≤ r ∧
        u' - l' = (r - l) / 2 ^ n ∧ f l' * f u' ≤ 0) := by
  intro n
  induction n with
  | zero =>
    intro l r h hf
    simp only [bisect]
    exact ⟨by linarith, by linarith,
      Or.inr ⟨l, r, le_rfl, by linarith, by linarith, le_rfl, by simp, hf⟩⟩
  | succ n ih =>
    intro l r h hf
    by_cases h1 : |f ((l + r) / 2)| < eps
    · simp only [bisect, if_pos h1]
      exact ⟨by linarith, by linarith, Or.inl h1⟩
    · by_cases h2 : f l * f ((l + r) / 2) ≤ 0
      · simp only [bisect, if_neg h1, if_pos h2]
        obtain ⟨a1, a2, a3⟩ := ih l ((l + r) / 2) (by linarith) h2
        refine ⟨a1, by linarith, ?_⟩
        rcases a3 with a3 | ⟨l', u', b1, b2, b3, b4, b5, b6⟩
        · exact Or.inl a3
        · right
          refine ⟨l', u', b1, b2, b3, by linarith, ?_, b6⟩
          rw [b5, pow_succ]
          first | ring | (field_simp; ring) | field_simp
      · simp only [bisect, if_neg h1, if_neg h2]
        have h2' : 0 < f l * f ((l + r) / 2) := not_le.mp h2
        have h3 : f ((l + r) / 2) * f r ≤ 0 := sign_aux _ _ _ hf h2'
        obtain ⟨a1, a2, a3⟩ := ih ((l + r) / 2) r (by linarith) h3
        refine ⟨by linarith, a2, ?_⟩
        rcases a3 with a3 | ⟨l', u', b1, b2, b3, b4, b5, b6⟩
        · exact Or.inl a3
        · right
          refine ⟨l', u', by linarith, b2, b3, b4, ?_, b6⟩
          rw [b5, pow_succ]
          first | ring | (field_simp; ring) | field_simp

/-- Main correctness theorem. -/
theorem findZero_correct (xs : List ℚ) (a b : ℚ) (fuel : ℕ) :
    (Pre xs a b fuel → ∃ r, findZero xs a b fuel = some r ∧ Post xs a b fuel r) ∧
    (¬ Pre xs a b fuel → findZero xs a b fuel = none) := by
  constructor
  · intro hp
    refine ⟨bisect (poly xs) fuel a b, by simp [findZero, hp], ?_⟩
    obtain ⟨_, hab, hf⟩ := hp
    obtain ⟨s1, s2, s3⟩ := bisect_spec (poly xs) fuel a b hab.le hf
    exact ⟨s1, s2, s3⟩
  · intro hp
    simp [findZero, hp]

theorem findZero_fuel_zero (xs : List ℚ) (a b : ℚ) (h : Pre xs a b 0) :
    findZero xs a b 0 = some ((a + b) / 2) := by
  simp [findZero, h, bisect]

theorem findZero_invalid (xs : List ℚ) (a b : ℚ) (fuel : ℕ) (h : ¬ a < b) :
    findZero xs a b fuel = none := by
  have : ¬ Pre xs a b fuel := fun hp => h hp.2.1
  simp [findZero, this]

theorem poly_example : poly [1, 2] (-1 / 2) = 0 := by
  norm_num [poly, polyAux]
