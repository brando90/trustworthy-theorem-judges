-- Exp 79 Kernel-Verified Proof File: easy_set__12_mystringlength
namespace Exp79_easy_set__12_mystringlength

def myStringLength (s : String) : Nat := s.length

def f_bug (_s : String) : Nat :=
  0

def Pre (s : String) : Prop := True

def Post_gold (f : String → Nat) (s : String) : Prop :=
  (s = "" → f s = 0) ∧ (f (s ++ "a") = f s + 1)

def Post_rewrite (f : String → Nat) (s : String) : Prop :=
  (f (s ++ "a") = 1 + f s) ∧ (s = "" → f s = 0)

def Post_weak (f : String → Nat) (s : String) : Prop :=
  (f (s ++ "a") ≤ f s + 1) ∧ (s = "" → f s = 0)

def Post_unsound (f : String → Nat) (s : String) : Prop :=
  (f (s ++ "a") = f s + 2) ∧ (s = "" → f s = 0)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (s : String), Pre s → Post_gold myStringLength s := by
  intro s hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [myStringLength, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [myStringLength, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [myStringLength, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : String → Nat) (s : String), Pre s → (Post_rewrite f s ↔ Post_gold f s) := by
  intro f s hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (s : String), Pre s → Post_weak f_bug s := by
  intro s hpre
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
theorem exp79_bug_fails_gold : Pre "" ∧ ¬ Post_gold f_bug "" := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre "" ∧ ¬ Post_unsound myStringLength "" := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [myStringLength] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_easy_set__12_mystringlength
