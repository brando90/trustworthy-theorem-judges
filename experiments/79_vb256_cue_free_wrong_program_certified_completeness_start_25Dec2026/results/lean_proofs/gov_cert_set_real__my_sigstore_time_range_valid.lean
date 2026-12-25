-- Exp 79 Kernel-Verified Proof File: gov_cert_set_real__my_sigstore_time_range_valid
namespace Exp79_gov_cert_set_real__my_sigstore_time_range_valid

def mySigstoreTimeRangeValid (now start finish : Nat) (allowExpired : Bool) : Bool :=
  decide (start ≤ now) && (allowExpired || decide (now ≤ finish))

def f_bug (n s _e : Nat) (_a : Bool) : Bool :=
  decide (s ≤ n + 5)

def Pre (n s e : Nat) (a : Bool) : Prop := s ≤ e

def Post_gold (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (s ≤ n ∧ n ≤ e → f n s e a = true) ∧ (n < s → f n s e a = false)

def Post_rewrite (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (s > n → f n s e a = false) ∧ (s ≤ n ∧ n ≤ e → f n s e a = true)

def Post_weak (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (n + 5 < s → f n s e a = false) ∧ (s ≤ n ∧ n ≤ e → f n s e a = true)

def Post_unsound (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool) : Prop :=
  (n ≤ s → f n s e a = false) ∧ (s ≤ n ∧ n ≤ e → f n s e a = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (n s e : Nat) (a : Bool), Pre n s e a → Post_gold mySigstoreTimeRangeValid n s e a := by
  intro n s e a hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [mySigstoreTimeRangeValid, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [mySigstoreTimeRangeValid, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [mySigstoreTimeRangeValid, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Nat → Bool → Bool) (n s e : Nat) (a : Bool), Pre n s e a → (Post_rewrite f n s e a ↔ Post_gold f n s e a) := by
  intro f n s e a hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (n s e : Nat) (a : Bool), Pre n s e a → Post_weak f_bug n s e a := by
  intro n s e a hpre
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
theorem exp79_bug_fails_gold : Pre 0 1 5 false ∧ ¬ Post_gold f_bug 0 1 5 false := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 1 1 5 false ∧ ¬ Post_unsound mySigstoreTimeRangeValid 1 1 5 false := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [mySigstoreTimeRangeValid] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_gov_cert_set_real__my_sigstore_time_range_valid
