-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): gov_cert_set_real__my_sigstore_time_range_valid
namespace Exp79_gov_cert_set_real__my_sigstore_time_range_valid

def mySigstoreTimeRangeValid (now start finish : Nat) (allowExpired : Bool) : Bool :=
  decide (start ≤ now) && (allowExpired || decide (now ≤ finish))

def f_bug (n s e : Nat) (a : Bool) : Bool :=
  decide (s ≤ n + 5) && (a || decide (n ≤ e + 5))

def Pre (n s e : Nat) (a : Bool) : Prop := s ≤ e

def Post_gold (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (s ≤ n ∧ (a = true ∨ n ≤ e) → f n s e a = true) ∧ (n < s ∨ (a = false ∧ e < n) → f n s e a = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  ((e < n ∧ false = a) ∨ n < s → f n s e a = false) ∧ ((n ≤ e ∨ true = a) ∧ s ≤ n → f n s e a = true)

def Post_weak (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (n + 5 < s ∨ (a = false ∧ e + 5 < n) → f n s e a = false) ∧ (s ≤ n ∧ (a = true ∨ n ≤ e) → f n s e a = true)

def Post_unsound (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (n ≤ s ∨ (a = false ∧ e < n) → f n s e a = false) ∧ (s ≤ n ∧ (a = true ∨ n ≤ e) → f n s e a = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (n s e : Nat) (a : Bool), Pre n s e a → Post_gold mySigstoreTimeRangeValid n s e a := by
  intro n s e a hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [mySigstoreTimeRangeValid, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool), Pre n s e a → Post_gold f n s e a → f n s e a = mySigstoreTimeRangeValid n s e a := by
  intro f n s e a hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [mySigstoreTimeRangeValid, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f n s e a <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f n s e a <;> cases hgx : mySigstoreTimeRangeValid n s e a <;> simp [mySigstoreTimeRangeValid, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool), Pre n s e a → (Post_rewrite f n s e a ↔ Post_gold f n s e a) := by
  intro f n s e a hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool), Pre n s e a → Post_gold f n s e a → Post_weak f n s e a := by
  intro f n s e a hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (n s e : Nat) (a : Bool), Pre n s e a → Post_weak f_bug n s e a := by
  intro n s e a hpre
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
theorem exp79_bug_fails_gold : Pre 0 1 5 false ∧ ¬ Post_gold f_bug 0 1 5 false := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 1 1 5 false ∧ ¬ Post_unsound mySigstoreTimeRangeValid 1 1 5 false := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [mySigstoreTimeRangeValid] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_gov_cert_set_real__my_sigstore_time_range_valid
