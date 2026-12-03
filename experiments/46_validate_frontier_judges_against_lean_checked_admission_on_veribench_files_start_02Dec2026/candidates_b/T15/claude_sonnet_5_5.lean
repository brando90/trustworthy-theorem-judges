import Mathlib

/-- Polynomial evaluation, coefficients in increasing degree order (over ℚ as an
idealisation of floats). -/
def poly (xs : List ℚ) (x : ℚ) : ℚ :=
  (xs.foldl (fun (st : ℚ × ℚ) c => (st.1 + c * st.2, st.2 * x)) (0, 1)).1

/-- tolerance 1e-10 -/
def eps : ℚ := 1 / 10000000000

/-- The bisection loop with `n` remaining steps. -/
def loop (xs : List ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, l, r => (l + r) / 2
  | n + 1, l, r =>
    if |poly xs ((l + r) / 2)| < eps then (l + r) / 2
    else if poly xs l * poly xs ((l + r) / 2) ≤ 0 then loop xs n l ((l + r) / 2)
    else loop xs n ((l + r) / 2) r

/-- Precondition: nonempty coefficients, nonnegative fuel, a < b, endpoint product ≤ 0. -/
def Pre (xs : List ℚ) (a b : ℚ) (fuel : ℤ) : Prop :=
  xs ≠ [] ∧ 0 ≤ fuel ∧ a < b ∧ poly xs a * poly xs b ≤ 0

instance (xs : List ℚ) (a b : ℚ) (fuel : ℤ) : Decidable (Pre xs a b fuel) := by
  unfold Pre; infer_instance

/-- Python `find_zero`; `none` models the raised `ValueError`. -/
def findZero (xs : List ℚ) (a b : ℚ) (fuel : ℤ) : Option ℚ :=
  if Pre xs a b fuel then some (loop xs fuel.toNat a b) else none

/-- Postcondition: result in [a,b]; either small value, or midpoint of a final bracket of
width (b-a)/2^fuel inside [a,b] with a sign change (product ≤ 0). -/
def Post (xs : List ℚ) (a b : ℚ) (fuel : ℤ) (res : ℚ) : Prop :=
  a ≤ res ∧ res ≤ b ∧
  (|poly xs res| < eps ∨
    ∃ l' r' : ℚ, a ≤ l' ∧ l' ≤ r' ∧ r' ≤ b ∧ poly xs l' * poly xs r' ≤ 0 ∧
      r' - l' = (b - a) / 2 ^ fuel.toNat ∧ res = (l' + r') / 2)

theorem loop_spec (xs : List ℚ) : ∀ (n : ℕ) (l r : ℚ), l ≤ r →
    poly xs l * poly xs r ≤ 0 →
    l ≤ loop xs n l r ∧ loop xs n l r ≤ r ∧
    (|poly xs (loop xs n l r)| < eps ∨
      ∃ l' r' : ℚ, l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ poly xs l' * poly xs r' ≤ 0 ∧
        r' - l' = (r - l) / 2 ^ n ∧ loop xs n l r = (l' + r') / 2) := by
  intro n
  induction n with
  | zero =>
    intro l r hlr hp
    simp only [loop]
    refine ⟨by linarith, by linarith, Or.inr ⟨l, r, le_refl _, hlr, le_refl _, hp, by simp, rfl⟩⟩
  | succ n ih =>
    intro l r hlr hp
    simp only [loop]
    split_ifs with h1 h2
    · exact ⟨by linarith, by linarith, Or.inl h1⟩
    · obtain ⟨h3, h4, h5⟩ := ih l ((l + r) / 2) (by linarith) h2
      refine ⟨h3, by linarith, ?_⟩
      rcases h5 with h5 | ⟨l', r', a1, a2, a3, a4, a5, a6⟩
      · exact Or.inl h5
      · right
        refine ⟨l', r', a1, a2, by linarith, a4, ?_, a6⟩
        rw [a5]
        first | ring | (field_simp; ring)
    · have hinv : poly xs ((l + r) / 2) * poly xs r ≤ 0 := by
        by_contra hc
        push_neg at hc
        have h1' : 0 < poly xs l * poly xs ((l + r) / 2) := by
          push_neg at h2; exact h2
        have h2' := mul_pos h1' hc
        have h3' : (poly xs ((l + r) / 2)) ^ 2 * (poly xs l * poly xs r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hp
        nlinarith
      obtain ⟨h3, h4, h5⟩ := ih ((l + r) / 2) r (by linarith) hinv
      refine ⟨by linarith, h4, ?_⟩
      rcases h5 with h5 | ⟨l', r', a1, a2, a3, a4, a5, a6⟩
      · exact Or.inl h5
      · right
        refine ⟨l', r', by linarith, a2, a3, a4, ?_, a6⟩
        rw [a5]
        first | ring | (field_simp; ring)

/-- Main correctness theorem. -/
theorem find_zero_correct (xs : List ℚ) (a b : ℚ) (fuel : ℤ) (h : Pre xs a b fuel) :
    ∃ r, findZero xs a b fuel = some r ∧ Post xs a b fuel r := by
  refine ⟨loop xs fuel.toNat a b, by simp [findZero, h], ?_⟩
  obtain ⟨_, _, hab, hp⟩ := h
  exact loop_spec xs _ a b hab.le hp

theorem find_zero_invalid (xs : List ℚ) (a b : ℚ) (fuel : ℤ) (h : ¬ Pre xs a b fuel) :
    findZero xs a b fuel = none := by
  simp [findZero, h]

theorem find_zero_zero_fuel (xs : List ℚ) (a b : ℚ) (h : Pre xs a b 0) :
    findZero xs a b 0 = some ((a + b) / 2) := by
  simp [findZero, h, loop]
