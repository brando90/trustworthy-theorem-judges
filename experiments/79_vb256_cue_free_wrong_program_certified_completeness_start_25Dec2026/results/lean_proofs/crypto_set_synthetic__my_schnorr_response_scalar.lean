-- Exp 79 Kernel-Verified Proof File: crypto_set_synthetic__my_schnorr_response_scalar
namespace Exp79_crypto_set_synthetic__my_schnorr_response_scalar

def mySchnorrResponseScalar (secret nonce challenge : Nat) : Nat :=
  nonce + challenge * secret

def f_bug (_s n _c : Nat) : Nat :=
  n

def Pre (s n c : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (c = 0 → f s n c = n) ∧ (c = 1 → f s n c = n + s)

def Post_rewrite (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (c = 1 → f s n c = s + n) ∧ (c = 0 → f s n c = n)

def Post_weak (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (c = 1 → n ≤ f s n c) ∧ (c = 0 → f s n c = n)

def Post_unsound (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (c = 1 → f s n c = n + s + 1) ∧ (c = 0 → f s n c = n)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (s n c : Nat), Pre s n c → Post_gold mySchnorrResponseScalar s n c := by
  intro s n c hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [mySchnorrResponseScalar, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [mySchnorrResponseScalar, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [mySchnorrResponseScalar, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Nat) (s n c : Nat), Pre s n c → (Post_rewrite f s n c ↔ Post_gold f s n c) := by
  intro f s n c hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (s n c : Nat), Pre s n c → Post_weak f_bug s n c := by
  intro s n c hpre
  unfold Pre at hpre
  unfold Post_weak
  constructor
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide

-- 4. Wrong program `f_bug` VIOLATES gold spec at concrete input `x_bug`!
theorem exp79_bug_fails_gold : Pre 1 0 1 ∧ ¬ Post_gold f_bug 1 0 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 1 ∧ ¬ Post_unsound mySchnorrResponseScalar 0 0 1 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [mySchnorrResponseScalar] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_crypto_set_synthetic__my_schnorr_response_scalar
