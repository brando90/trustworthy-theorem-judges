-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): crypto_set_synthetic__my_schnorr_response_scalar
namespace Exp79_crypto_set_synthetic__my_schnorr_response_scalar

def mySchnorrResponseScalar (secret nonce challenge : Nat) : Nat :=
  nonce + challenge * secret

def f_bug (s n c : Nat) : Nat :=
  n + c * s + 1

def Pre (s n c : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (n + c * s ≤ f s n c) ∧ (f s n c ≤ n + c * s)

def Post_rewrite (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (f s n c ≤ s * c + n) ∧ (s * c + n ≤ f s n c)

def Post_weak (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (f s n c ≤ n + c * s + 5) ∧ (n + c * s ≤ f s n c)

def Post_unsound (f : Nat → Nat → Nat → Nat) (s n c : Nat) : Prop :=
  (f s n c ≤ n + c * s + 1) ∧ (n + c * s + 1 ≤ f s n c)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (s n c : Nat), Pre s n c → Post_gold mySchnorrResponseScalar s n c := by
  intro s n c hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [mySchnorrResponseScalar, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Nat) (s n c : Nat), Pre s n c → Post_gold f s n c → f s n c = mySchnorrResponseScalar s n c := by
  intro f s n c hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [mySchnorrResponseScalar, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f s n c <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f s n c <;> cases hgx : mySchnorrResponseScalar s n c <;> simp [mySchnorrResponseScalar, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Nat) (s n c : Nat), Pre s n c → (Post_rewrite f s n c ↔ Post_gold f s n c) := by
  intro f s n c hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Nat) (s n c : Nat), Pre s n c → Post_gold f s n c → Post_weak f s n c := by
  intro f s n c hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (s n c : Nat), Pre s n c → Post_weak f_bug s n c := by
  intro s n c hpre
  unfold Pre at hpre
  unfold Post_weak
  constructor
  · try intro h
    try simp [f_bug, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals first | done | omega | decide | grind
  · try intro h
    try simp [f_bug, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals first | done | omega | decide | grind

-- 6. Wrong program `f_bug` VIOLATES gold spec at concrete input `x_bug`!
theorem exp79_bug_fails_gold : Pre 0 0 0 ∧ ¬ Post_gold f_bug 0 0 0 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 0 ∧ ¬ Post_unsound mySchnorrResponseScalar 0 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [mySchnorrResponseScalar] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_crypto_set_synthetic__my_schnorr_response_scalar
