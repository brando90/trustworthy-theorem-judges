-- Exp 79 Kernel-Verified Proof File: security_set__security_6858__safe__156_unsafepostauthority_safe
namespace Exp79_security_set__security_6858__safe__156_unsafepostauthority_safe

def safeMakePost (username _content token : String) : Bool :=
  token == "tok_" ++ username

def f_bug (u _c t : String) : Bool :=
  decide (t.length + 10 > ("tok_" ++ u).length)

def Pre (u c t : String) : Prop := True

def Post_gold (f : String → String → String → Bool) (u c t : String) : Prop :=
  (t = "tok_" ++ u → f u c t = true) ∧ (t.length + 1 ≤ ("tok_" ++ u).length → f u c t = false)

def Post_rewrite (f : String → String → String → Bool) (u c t : String) : Prop :=
  (("tok_" ++ u).length ≥ t.length + 1 → f u c t = false) ∧ (t = "tok_" ++ u → f u c t = true)

def Post_weak (f : String → String → String → Bool) (u c t : String) : Prop :=
  (t.length + 10 ≤ ("tok_" ++ u).length → f u c t = false) ∧ (t = "tok_" ++ u → f u c t = true)

def Post_unsound (f : String → String → String → Bool) (u c t : String) : Prop :=
  (t.length ≤ ("tok_" ++ u).length → f u c t = false) ∧ (t = "tok_" ++ u → f u c t = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (u c t : String), Pre u c t → Post_gold safeMakePost u c t := by
  intro u c t hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [safeMakePost, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [safeMakePost, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [safeMakePost, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : String → String → String → Bool) (u c t : String), Pre u c t → (Post_rewrite f u c t ↔ Post_gold f u c t) := by
  intro f u c t hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (u c t : String), Pre u c t → Post_weak f_bug u c t := by
  intro u c t hpre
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
theorem exp79_bug_fails_gold : Pre "a" "" "" ∧ ¬ Post_gold f_bug "a" "" "" := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre "a" "" "tok_a" ∧ ¬ Post_unsound safeMakePost "a" "" "tok_a" := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeMakePost] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__156_unsafepostauthority_safe
