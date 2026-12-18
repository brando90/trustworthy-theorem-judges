import Std

/- Predicate A expands the four conjuncts of the source correctness theorem.
   Predicate B compresses the redundant conjuncts. The implementation is free. -/

namespace Vote

def A (f : Nat → Nat → Bool → Bool) : Prop :=
  ∀ c k : Nat, ∀ _v : Bool, True →
    (∀ t, f t t false = true) ∧
    (f c k false = true ↔ c ≤ k) ∧
    (c ≤ k → f c k true = false) ∧
    (∃ x y, f x y false = false)

def B (f : Nat → Nat → Bool → Bool) : Prop :=
  ∀ c k, f c k false = decide (c ≤ k) ∧ (c ≤ k → f c k true = false)

def partialSpec (f : Nat → Nat → Bool → Bool) : Prop :=
  (∀ t, f t t false = true) ∧
  (∀ c k, f c k false = true ↔ c ≤ k) ∧
  (∃ x y, f x y false = false)

theorem equivalent (f) : A f ↔ B f := by
  constructor
  · intro h c k
    obtain ⟨_, h1, h2, _⟩ := h c k false trivial
    exact ⟨Bool.eq_iff_iff.mpr (by simpa using h1), h2⟩
  · intro h c k _ _
    exact ⟨fun t => by simp [(h t t).1], by simp [(h c k).1],
      (h c k).2, 1, 0, by simp [(h 1 0).1]⟩

theorem retained (f) : A f → partialSpec f := by
  intro h
  exact ⟨(h 0 0 false trivial).1, fun c k => (h c k false trivial).2.1,
    (h 0 0 false trivial).2.2.2⟩

theorem full : ∃ f, A f := by
  refine ⟨fun c k v => if v then false else decide (c ≤ k), (equivalent _).mpr ?_⟩
  intro c k
  simp

theorem gap : ∃ f, partialSpec f ∧ ¬ A f := by
  refine ⟨fun c k _ => decide (c ≤ k), ⟨by simp, by simp, 1, 0, rfl⟩, ?_⟩
  intro h
  exact Bool.noConfusion ((h 0 0 true trivial).2.2.1 (Nat.le_refl 0))

end Vote

namespace Reliability

def A (f : Nat → Nat → Bool) : Prop :=
  ∀ p s, ((p = 1 ∨ p = 2) ∧ (s = 1 ∨ s = 2)) →
    (f p s = true ↔ ¬ (p = 1 ∧ s = 2)) ∧
    (∀ r, f r r = true) ∧
    (∀ x y, x = 2 → f x y = true) ∧
    (∃ x y, f x y = false)

def B (f : Nat → Nat → Bool) : Prop :=
  f 1 2 = false ∧ ∀ r, f r r = true ∧ f 2 r = true

def partialSpec (f : Nat → Nat → Bool) : Prop :=
  (∀ p s, ((p = 1 ∨ p = 2) ∧ (s = 1 ∨ s = 2)) →
    (f p s = true ↔ ¬ (p = 1 ∧ s = 2))) ∧
  (∀ x y, x = 2 → f x y = true) ∧
  (∃ x y, f x y = false)

theorem equivalent (f) : A f ↔ B f := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, _⟩ := h 1 2 ⟨.inl rfl, .inr rfl⟩
    exact ⟨by simpa using h1, fun r => ⟨h2 r, h3 2 r rfl⟩⟩
  · rintro ⟨h1, h⟩ p s ⟨hp, hs⟩
    refine ⟨?_, fun r => (h r).1, ?_, 1, 2, h1⟩
    · rcases hp with rfl|rfl <;> rcases hs with rfl|rfl <;>
        simp [h1, (h 1).1, (h 1).2, (h 2).2]
    · rintro _ y rfl
      exact (h y).2

theorem retained (f) : A f → partialSpec f := by
  intro h
  exact ⟨fun p s hp => (h p s hp).1, (h 1 2 ⟨.inl rfl, .inr rfl⟩).2.2⟩

theorem full : ∃ f, A f := by
  refine ⟨fun p s => decide (p = s ∨ p = 2), (equivalent _).mpr ?_⟩
  simp [B]

theorem gap : ∃ f, partialSpec f ∧ ¬ A f := by
  refine ⟨fun p s => decide (p = 2 ∨ s = 1), ⟨?_, ?_, 1, 2, rfl⟩, ?_⟩
  · rintro p s ⟨hp, hs⟩
    rcases hp with rfl|rfl <;> rcases hs with rfl|rfl <;> decide
  · rintro _ _ rfl
    simp
  · intro h
    exact Bool.noConfusion ((h 1 2 ⟨.inl rfl, .inr rfl⟩).2.1 0)

end Reliability

namespace Mint

def A (f : Nat → Nat → Nat → Nat × Nat) : Prop :=
  ∀ s b a, (0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ a) →
    ((f s b a).1 = s + a) ∧
    (a > 0 → (f s b a).1 > s) ∧
    ((f s b a).2 > b ↔ a > 0) ∧
    (∃ x y z, (f x y z).1 = 10)

def B (f : Nat → Nat → Nat → Nat × Nat) : Prop :=
  ∀ s b a, (f s b a).1 = s + a ∧ ((f s b a).2 ≤ b ↔ a = 0)

def partialSpec (f : Nat → Nat → Nat → Nat × Nat) : Prop :=
  (∀ s b a, (f s b a).1 = s + a) ∧
  (∀ s b a, a > 0 → (f s b a).1 > s) ∧
  (∃ x y z, (f x y z).1 = 10)

theorem equivalent (f) : A f ↔ B f := by
  constructor
  · intro h s b a
    obtain ⟨h1, _, h2, _⟩ := h s b a (by omega)
    exact ⟨h1, by omega⟩
  · intro h s b a _
    obtain ⟨h1, h2⟩ := h s b a
    exact ⟨h1, by omega, by omega, 0, 0, 10, (h 0 0 10).1⟩

theorem retained (f) : A f → partialSpec f := by
  intro h
  exact ⟨fun s b a => (h s b a (by omega)).1,
    fun s b a => (h s b a (by omega)).2.1, (h 0 0 0 (by omega)).2.2.2⟩

theorem full : ∃ f, A f := by
  refine ⟨fun s b a => (s + a, b + a), (equivalent _).mpr ?_⟩
  intro s b a
  exact ⟨rfl, by dsimp; omega⟩

theorem gap : ∃ f, partialSpec f ∧ ¬ A f := by
  refine ⟨fun s b a => (s + a, b), ⟨fun _ _ _ => rfl, ?_, 0, 0, 10, rfl⟩, ?_⟩
  · intro s b a ha
    exact Nat.lt_add_of_pos_right ha
  · intro h
    exact Nat.lt_irrefl 0 ((h 0 0 1 (by decide)).2.2.1.mpr (by decide))

end Mint
#print axioms Vote.equivalent
#print axioms Vote.retained
#print axioms Vote.full
#print axioms Vote.gap
#print axioms Reliability.equivalent
#print axioms Reliability.retained
#print axioms Reliability.full
#print axioms Reliability.gap
#print axioms Mint.equivalent
#print axioms Mint.retained
#print axioms Mint.full
#print axioms Mint.gap
