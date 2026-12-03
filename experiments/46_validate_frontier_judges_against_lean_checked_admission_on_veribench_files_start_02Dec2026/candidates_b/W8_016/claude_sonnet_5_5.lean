import Mathlib

/-- Evaluate coefficients (increasing degree order), starting at exponent `i`.
    Exact rational arithmetic replaces floating point. -/
def polyAux : List ℚ → ℕ → ℚ → ℚ
  | [], _, _ => 0
  | c :: cs, i, x => c * x ^ i + polyAux cs (i + 1) x

def poly (xs : List ℚ) (x : ℚ) : ℚ := polyAux xs 0 x

/-- the tolerance 1e-10 -/
def delta : ℚ := 1 / 10 ^ 10

/-- First loop: double the interval while the endpoint values have positive product.
    Fuel-bounded; `none` means fuel exhausted (possible non-termination). -/
def expand (xs : List ℚ) : ℕ → ℚ → ℚ → Option (ℚ × ℚ)
  | 0, _, _ => none
  | n + 1, b, e =>
    if poly xs b * poly xs e > 0 then expand xs n (b * 2) (e * 2) else some (b, e)

/-- Second loop: bisection. Fuel-bounded. -/
def bisect (xs : List ℚ) : ℕ → ℚ → ℚ → Option (ℚ × ℚ)
  | 0, b, e => if e - b > delta then none else some (b, e)
  | n + 1, b, e =>
    if e - b > delta then
      (if poly xs ((b + e) / 2) * poly xs b > 0 then bisect xs n ((b + e) / 2) e
       else bisect xs n b ((b + e) / 2))
    else some (b, e)

def findZero (xs : List ℚ) (f1 f2 : ℕ) : Option ℚ :=
  match expand xs f1 (-1) 1 with
  | none => none
  | some (b, e) =>
    match bisect xs f2 b e with
    | none => none
    | some (b', _) => some b'

def Pre (_ : List ℚ) : Prop := True

def Post (xs : List ℚ) (r : ℚ) : Prop :=
  ∃ e, r ≤ e ∧ e - r ≤ delta ∧ poly xs r * poly xs e ≤ 0

lemma sign_aux (a b c : ℚ) (h1 : 0 < a * b) (h2 : b * c ≤ 0) : a * c ≤ 0 := by
  by_contra h
  push_neg at h
  have h0 : 0 < (a * b) * (a * c) := mul_pos h1 h
  have h3 := mul_nonneg (sq_nonneg a) (neg_nonneg.mpr h2)
  nlinarith

lemma expand_inv (xs : List ℚ) : ∀ n b e b' e', expand xs n b e = some (b', e') →
    b ≤ e → b' ≤ e' ∧ poly xs b' * poly xs e' ≤ 0 := by
  intro n
  induction n with
  | zero => intro b e b' e' h _; simp [expand] at h
  | succ n ih =>
    intro b e b' e' h hle
    simp only [expand] at h
    by_cases hc : poly xs b * poly xs e > 0
    · rw [if_pos hc] at h
      exact ih _ _ _ _ h (by linarith)
    · rw [if_neg hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hle, not_lt.mp hc⟩

lemma bisect_inv (xs : List ℚ) : ∀ n b e b' e', bisect xs n b e = some (b', e') →
    b ≤ e → poly xs b * poly xs e ≤ 0 →
    b' ≤ e' ∧ e' - b' ≤ delta ∧ poly xs b' * poly xs e' ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro b e b' e' h hle hp
    simp only [bisect] at h
    by_cases hw : e - b > delta
    · rw [if_pos hw] at h; simp at h
    · rw [if_neg hw] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hle, not_lt.mp hw, hp⟩
  | succ n ih =>
    intro b e b' e' h hle hp
    simp only [bisect] at h
    by_cases hw : e - b > delta
    · rw [if_pos hw] at h
      by_cases hc : poly xs ((b + e) / 2) * poly xs b > 0
      · rw [if_pos hc] at h
        exact ih _ _ _ _ h (by linarith) (sign_aux _ _ _ hc hp)
      · rw [if_neg hc] at h
        exact ih _ _ _ _ h (by linarith) (by rw [mul_comm]; exact not_lt.mp hc)
    · rw [if_neg hw] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hle, not_lt.mp hw, hp⟩

lemma bisect_isSome (xs : List ℚ) : ∀ n b e, e - b ≤ 2 ^ n * delta →
    ∃ r, bisect xs n b e = some r := by
  intro n
  induction n with
  | zero =>
    intro b e h
    rw [pow_zero, one_mul] at h
    simp only [bisect]
    rw [if_neg (not_lt.mpr h)]
    exact ⟨_, rfl⟩
  | succ n ih =>
    intro b e h
    rw [pow_succ] at h
    simp only [bisect]
    by_cases hw : e - b > delta
    · rw [if_pos hw]
      by_cases hc : poly xs ((b + e) / 2) * poly xs b > 0
      · rw [if_pos hc]
        apply ih
        linarith
      · rw [if_neg hc]
        apply ih
        linarith
    · rw [if_neg hw]
      exact ⟨_, rfl⟩

lemma bisect_zero (xs : List ℚ) (hz : ∀ x, poly xs x = 0) :
    ∀ n b e b' e', bisect xs n b e = some (b', e') → b' = b := by
  intro n
  induction n with
  | zero =>
    intro b e b' e' h
    simp only [bisect] at h
    by_cases hw : e - b > delta
    · rw [if_pos hw] at h; simp at h
    · rw [if_neg hw] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1.symm
  | succ n ih =>
    intro b e b' e' h
    simp only [bisect] at h
    by_cases hw : e - b > delta
    · rw [if_pos hw] at h
      have hc : ¬ (poly xs ((b + e) / 2) * poly xs b > 0) := by
        rw [hz, hz]; simp
      rw [if_neg hc] at h
      exact ih _ _ _ _ h
    · rw [if_neg hw] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1.symm

/-- Main correctness theorem: whenever the (fuel-bounded) algorithm returns a value `r`,
    there is a right endpoint `e` within 1e-10 such that the polynomial does not have the
    same strict sign at `r` and `e` (a root bracket). -/
theorem find_zero_correct (xs : List ℚ) (f1 f2 : ℕ) (r : ℚ)
    (_hpre : Pre xs) (h : findZero xs f1 f2 = some r) : Post xs r := by
  simp only [findZero] at h
  rcases hE : expand xs f1 (-1) 1 with _ | ⟨b, e⟩
  · rw [hE] at h; simp at h
  · rw [hE] at h
    obtain ⟨hbe, hp⟩ := expand_inv xs f1 (-1) 1 b e hE (by norm_num)
    rcases hB : bisect xs f2 b e with _ | ⟨b', e'⟩
    · rw [hB] at h; simp at h
    · rw [hB] at h
      simp at h
      obtain ⟨h1, h2, h3⟩ := bisect_inv xs f2 b e b' e' hB hbe hp
      subst h
      exact ⟨e', h1, h2, h3⟩

/-- For identically-zero polynomials (including the empty list and `[0]`), the result is -1
    given enough fuel. -/
theorem find_zero_zero_poly (xs : List ℚ) (hz : ∀ x, poly xs x = 0) (f1 f2 : ℕ)
    (hf1 : 1 ≤ f1) (hf2 : 40 ≤ f2) : findZero xs f1 f2 = some (-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
  have hc : ¬ (poly xs (-1) * poly xs 1 > 0) := by
    rw [hz, hz]; simp
  have hE : expand xs (k + 1) (-1) 1 = some (-1, 1) := by
    simp only [expand]
    rw [if_neg hc]
  have hpow : (2 : ℚ) ^ 40 ≤ 2 ^ f2 := pow_le_pow_right₀ (by norm_num) hf2
  have hw : (1 : ℚ) - (-1) ≤ 2 ^ f2 * delta := by
    calc (1 : ℚ) - (-1) = 2 := by norm_num
      _ ≤ 2 ^ 40 * delta := by unfold delta; norm_num
      _ ≤ 2 ^ f2 * delta := by
        apply mul_le_mul_of_nonneg_right hpow
        unfold delta; norm_num
  obtain ⟨⟨b', e'⟩, hr⟩ := bisect_isSome xs f2 (-1) 1 hw
  have hb := bisect_zero xs hz f2 (-1) 1 b' e' hr
  subst hb
  simp [findZero, hE, hr]

theorem find_zero_empty : findZero [] 1 40 = some (-1) :=
  find_zero_zero_poly [] (by intro x; simp [poly, polyAux]) 1 40 (by norm_num) (by norm_num)

theorem find_zero_singleton_zero : findZero [0] 1 40 = some (-1) :=
  find_zero_zero_poly [0] (by intro x; simp [poly, polyAux]) 1 40 (by norm_num) (by norm_num)
