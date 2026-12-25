-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__133_unsafednsspoofing_safe
namespace Exp79_security_set__security_6858__safe__133_unsafednsspoofing_safe

def safeDnsCheck (queryId responseId : Nat) : Bool :=
  queryId == responseId

def f_bug (q r : Nat) : Bool :=
  decide (q < r + 10 ∧ r < q + 10)

def Pre (q r : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Bool) (q r : Nat) : Prop :=
  (q = r → f q r = true) ∧ (q + 1 ≤ r ∨ r + 1 ≤ q → f q r = false)

def Post_rewrite (f : Nat → Nat → Bool) (q r : Nat) : Prop :=
  (r ≥ q + 1 ∨ q ≥ r + 1 → f q r = false) ∧ (q = r → f q r = true)

def Post_weak (f : Nat → Nat → Bool) (q r : Nat) : Prop :=
  (q + 10 ≤ r ∨ r + 10 ≤ q → f q r = false) ∧ (q = r → f q r = true)

def Post_unsound (f : Nat → Nat → Bool) (q r : Nat) : Prop :=
  (q ≤ r ∨ r + 1 ≤ q → f q r = false) ∧ (q = r → f q r = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (q r : Nat), Pre q r → Post_gold safeDnsCheck q r := by
  intro q r hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safeDnsCheck, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safeDnsCheck, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safeDnsCheck, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Bool) (q r : Nat), Pre q r → (Post_rewrite f q r ↔ Post_gold f q r) := by
  intro f q r hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (q r : Nat), Pre q r → Post_weak f_bug q r := by
  intro q r hpre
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
theorem exp79_bug_fails_gold : Pre 0 1 ∧ ¬ Post_gold f_bug 0 1 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 ∧ ¬ Post_unsound safeDnsCheck 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeDnsCheck] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__133_unsafednsspoofing_safe
