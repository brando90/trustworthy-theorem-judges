-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): rfc_set_synthetic__my_http_status_class
namespace Exp79_rfc_set_synthetic__my_http_status_class

def myHttpStatusClass (code : Nat) : Nat := code / 100

def f_bug (c : Nat) : Nat :=
  if c < 200 then 0 else c / 100

def Pre (c : Nat) : Prop := 100 ≤ c ∧ c ≤ 599

def Post_gold (f : Nat → Nat) (c : Nat) : Prop :=
  (f c * 100 ≤ c) ∧ (c ≤ f c * 100 + 99)

def Post_rewrite (f : Nat → Nat) (c : Nat) : Prop :=
  (c ≤ 99 + 100 * f c) ∧ (100 * f c ≤ c)

def Post_weak (f : Nat → Nat) (c : Nat) : Prop :=
  (c ≤ f c * 100 + 199) ∧ (f c * 100 ≤ c)

def Post_unsound (f : Nat → Nat) (c : Nat) : Prop :=
  (c ≤ f c * 100 + 49) ∧ (f c * 100 ≤ c)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (c : Nat), Pre c → Post_gold myHttpStatusClass c := by
  intro c hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [myHttpStatusClass, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat) (c : Nat), Pre c → Post_gold f c → f c = myHttpStatusClass c := by
  intro f c hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [myHttpStatusClass, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f c <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f c <;> cases hgx : myHttpStatusClass c <;> simp [myHttpStatusClass, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat) (c : Nat), Pre c → (Post_rewrite f c ↔ Post_gold f c) := by
  intro f c hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat) (c : Nat), Pre c → Post_gold f c → Post_weak f c := by
  intro f c hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (c : Nat), Pre c → Post_weak f_bug c := by
  intro c hpre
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
theorem exp79_bug_fails_gold : Pre 150 ∧ ¬ Post_gold f_bug 150 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 150 ∧ ¬ Post_unsound myHttpStatusClass 150 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [myHttpStatusClass] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_rfc_set_synthetic__my_http_status_class
