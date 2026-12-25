-- Exp 79 Kernel-Verified Proof File: rfc_set_synthetic__my_http_status_class
namespace Exp79_rfc_set_synthetic__my_http_status_class

def myHttpStatusClass (code : Nat) : Nat := code / 100

def f_bug (c : Nat) : Nat :=
  if c ≤ 205 then 2 else 3

def Pre (c : Nat) : Prop := 100 ≤ c ∧ c ≤ 599

def Post_gold (f : Nat → Nat) (c : Nat) : Prop :=
  (1 ≤ f c ∧ f c ≤ 5) ∧ (200 ≤ c ∧ c ≤ 299 → f c = 2)

def Post_rewrite (f : Nat → Nat) (c : Nat) : Prop :=
  (c ≥ 200 ∧ 299 ≥ c → f c = 2) ∧ (1 ≤ f c ∧ f c ≤ 5)

def Post_weak (f : Nat → Nat) (c : Nat) : Prop :=
  (200 ≤ c ∧ c ≤ 205 → f c = 2) ∧ (1 ≤ f c ∧ f c ≤ 5)

def Post_unsound (f : Nat → Nat) (c : Nat) : Prop :=
  (200 ≤ c ∧ c ≤ 399 → f c = 2) ∧ (1 ≤ f c ∧ f c ≤ 5)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (c : Nat), Pre c → Post_gold myHttpStatusClass c := by
  intro c hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [myHttpStatusClass, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [myHttpStatusClass, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [myHttpStatusClass, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat) (c : Nat), Pre c → (Post_rewrite f c ↔ Post_gold f c) := by
  intro f c hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (c : Nat), Pre c → Post_weak f_bug c := by
  intro c hpre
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
theorem exp79_bug_fails_gold : Pre 250 ∧ ¬ Post_gold f_bug 250 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 300 ∧ ¬ Post_unsound myHttpStatusClass 300 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [myHttpStatusClass] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_rfc_set_synthetic__my_http_status_class
