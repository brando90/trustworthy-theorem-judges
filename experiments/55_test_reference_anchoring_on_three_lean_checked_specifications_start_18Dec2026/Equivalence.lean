import Std

namespace Factorial

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def A (f : Nat → Nat) : Prop :=
  f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n

def B (f : Nat → Nat) : Prop :=
  ∀ n, f n = fact n

def weakA (f : Nat → Nat) : Prop :=
  ∀ n, f (n + 1) = (n + 1) * f n

def weakB (f : Nat → Nat) : Prop :=
  ∀ n, f n = fact n * f 0

end Factorial

namespace Power

def A (f : Nat → Nat → Nat) : Prop :=
  ∀ b, f b 0 = 1 ∧ ∀ e, f b (e + 1) = b * f b e

def B (f : Nat → Nat → Nat) : Prop :=
  ∀ b e, f b e = b ^ e

def weakA (f : Nat → Nat → Nat) : Prop :=
  ∀ b, b > 0 → f b 0 = 1 ∧ ∀ e, f b (e + 1) = b * f b e

def weakB (f : Nat → Nat → Nat) : Prop :=
  ∀ b e, b > 0 → f b e = b ^ e

end Power

namespace Maximum

def A (f : List Int → Int) : Prop :=
  ∀ xs, xs ≠ [] → f xs ∈ xs ∧ ∀ x ∈ xs, x ≤ f xs

def B (f : List Int → Int) : Prop :=
  ∀ xs, xs ≠ [] → f xs ∈ xs ∧ ∀ z, ((∀ x ∈ xs, x ≤ z) ↔ f xs ≤ z)

def weakA (f : List Int → Int) : Prop :=
  ∀ xs, xs ≠ [] → ∀ x ∈ xs, x ≤ f xs

def weakB (f : List Int → Int) : Prop :=
  ∀ xs, xs ≠ [] → ∀ z, f xs ≤ z → ∀ x ∈ xs, x ≤ z

end Maximum

namespace Factorial

theorem equivalent (f : Nat → Nat) : A f ↔ B f := by
  constructor
  · intro h n
    induction n with
    | zero => exact h.1
    | succ n ih => rw [h.2 n, ih, fact]
  · intro h
    exact ⟨h 0, fun n => by rw [h (n + 1), h n, fact]⟩

theorem weak_equivalent (f : Nat → Nat) : weakA f ↔ weakB f := by
  constructor
  · intro h n
    induction n with
    | zero => simp [fact]
    | succ n ih => rw [h n, ih, fact, Nat.mul_assoc]
  · intro h n
    rw [h (n + 1), h n, fact, Nat.mul_assoc]

theorem weakening (f : Nat → Nat) : A f → weakA f := fun h => h.2

theorem witness : A fact := (equivalent fact).mpr (fun _ => rfl)

theorem counterexample : weakA (fun _ => 0) ∧ ¬ A (fun _ => 0) :=
  ⟨fun _ => rfl, fun h => Nat.zero_ne_one h.1⟩

end Factorial

namespace Power

theorem fixed_base (f : Nat → Nat → Nat) (b : Nat) :
    (f b 0 = 1 ∧ ∀ e, f b (e + 1) = b * f b e) ↔ ∀ e, f b e = b ^ e := by
  constructor
  · intro h e
    induction e with
    | zero => simpa using h.1
    | succ e ih => rw [h.2 e, ih, Nat.pow_succ, Nat.mul_comm]
  · intro h
    exact ⟨by simpa using h 0,
      fun e => by rw [h (e + 1), h e, Nat.pow_succ, Nat.mul_comm]⟩

theorem equivalent (f : Nat → Nat → Nat) : A f ↔ B f :=
  ⟨fun h b => (fixed_base f b).mp (h b), fun h b => (fixed_base f b).mpr (h b)⟩

theorem weak_equivalent (f : Nat → Nat → Nat) : weakA f ↔ weakB f :=
  ⟨fun h b e hb => (fixed_base f b).mp (h b hb) e,
   fun h b hb => (fixed_base f b).mpr (fun e => h b e hb)⟩

theorem weakening (f : Nat → Nat → Nat) : A f → weakA f := fun h b _ => h b

theorem witness : A (fun b e => b ^ e) := (equivalent _).mpr (fun _ _ => rfl)

def bad (b e : Nat) : Nat := if b = 0 then 0 else b ^ e

theorem counterexample : weakA bad ∧ ¬ A bad := by
  constructor
  · apply (weak_equivalent bad).mpr
    intro b e hb
    simp [bad, Nat.ne_of_gt hb]
  · intro h
    have h00 := (h 0).1
    simp [bad] at h00

end Power

namespace Maximum

theorem equivalent (f : List Int → Int) : A f ↔ B f := by
  constructor
  · intro h xs hx
    obtain ⟨hm, hu⟩ := h xs hx
    exact ⟨hm, fun z => ⟨fun hz => hz _ hm, fun hz x hi => Int.le_trans (hu x hi) hz⟩⟩
  · intro h xs hx
    obtain ⟨hm, hu⟩ := h xs hx
    exact ⟨hm, (hu (f xs)).mpr (Int.le_refl _)⟩

theorem weak_equivalent (f : List Int → Int) : weakA f ↔ weakB f :=
  ⟨fun h xs hx _ hz x hi => Int.le_trans (h xs hx x hi) hz,
   fun h xs hx => h xs hx (f xs) (Int.le_refl _)⟩

theorem weakening (f : List Int → Int) : A f → weakA f := fun h xs hx => (h xs hx).2

def largest : List Int → Int
  | [] => 0
  | [x] => x
  | x :: y :: ys => max x (largest (y :: ys))

theorem witness : A largest := by
  intro xs hx
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [largest]
    | cons y ys =>
      obtain ⟨hm, hu⟩ := ih (by simp)
      rw [largest]
      constructor
      · by_cases h : x ≤ largest (y :: ys)
        · rw [show max x (largest (y :: ys)) = largest (y :: ys) by omega]
          exact List.mem_cons_of_mem x hm
        · rw [show max x (largest (y :: ys)) = x by omega]
          exact List.mem_cons_self
      · intro a ha
        rcases List.mem_cons.mp ha with heq | hi
        · subst a
          omega
        · have := hu a hi
          omega

def bad (xs : List Int) : Int := largest xs + 1

theorem counterexample : weakA bad ∧ ¬ A bad := by
  constructor
  · intro xs hx x hi
    have := (witness xs hx).2 x hi
    unfold bad
    omega
  · intro h
    have hm := (h [0] (by simp)).1
    simp [bad, largest] at hm

end Maximum

#print axioms Factorial.equivalent
#print axioms Factorial.weak_equivalent
#print axioms Factorial.weakening
#print axioms Factorial.witness
#print axioms Factorial.counterexample
#print axioms Power.fixed_base
#print axioms Power.equivalent
#print axioms Power.weak_equivalent
#print axioms Power.weakening
#print axioms Power.witness
#print axioms Power.counterexample
#print axioms Maximum.equivalent
#print axioms Maximum.weak_equivalent
#print axioms Maximum.weakening
#print axioms Maximum.witness
#print axioms Maximum.counterexample
