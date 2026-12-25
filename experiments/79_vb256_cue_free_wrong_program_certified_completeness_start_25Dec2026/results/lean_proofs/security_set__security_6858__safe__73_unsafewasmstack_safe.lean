-- Exp 79 Kernel-Verified Proof File (AMENDMENT_01): security_set__security_6858__safe__73_unsafewasmstack_safe
namespace Exp79_security_set__security_6858__safe__73_unsafewasmstack_safe

def safeWasmStack (stackDepth maxDepth : Nat) : Bool :=
  stackDepth ≤ maxDepth

def f_bug (d m : Nat) : Bool :=
  decide (d < m + 5)

def Pre (d m : Nat) : Prop := True

def Post_gold (f : Nat → Nat → Bool) (d m : Nat) : Prop :=
  (d ≤ m → f d m = true) ∧ (m + 1 ≤ d → f d m = false)

def Post_rewrite (f : Nat → Nat → Bool) (d m : Nat) : Prop :=
  (1 + m ≤ d → f d m = false) ∧ (d ≤ m + 0 → f d m = true)

def Post_weak (f : Nat → Nat → Bool) (d m : Nat) : Prop :=
  (m + 5 ≤ d → f d m = false) ∧ (d ≤ m → f d m = true)

def Post_unsound (f : Nat → Nat → Bool) (d m : Nat) : Prop :=
  (m + 0 ≤ d → f d m = false) ∧ (d ≤ m → f d m = true)

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ (d m : Nat), Pre d m → Post_gold safeWasmStack d m := by
  intro d m hpre
  unfold Pre at hpre
  unfold Post_gold
  first
  | (constructor <;> (try intro h) <;> (try simp [safeWasmStack, decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> first | done | omega | decide | rfl | grind)
  | grind

-- 2. Gold spec UNIQUELY characterizes fn_gold (100% completeness certificate!)
theorem exp79_gold_unique : ∀ (f : Nat → Nat → Bool) (d m : Nat), Pre d m → Post_gold f d m → f d m = safeWasmStack d m := by
  intro f d m hpre hgold
  unfold Pre at hpre
  unfold Post_gold at hgold
  first
  | omega
  | (try simp [safeWasmStack, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | grind | (rcases hgold with ⟨h1, h2⟩; cases hfx : f d m <;> simp_all <;> first | omega | grind))
  | (rcases hgold with ⟨h1, h2⟩; cases hfx : f d m <;> cases hgx : safeWasmStack d m <;> simp [safeWasmStack, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> first | done | omega | grind)

-- 3. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : Nat → Nat → Bool) (d m : Nat), Pre d m → (Post_rewrite f d m ↔ Post_gold f d m) := by
  intro f d m hpre
  unfold Post_rewrite Post_gold
  first | grind | (constructor <;> intro h <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm, Nat.mul_comm] <;> try omega)

-- 4. Gold spec implies weakened spec (for ALL implementations f!)
theorem exp79_gold_implies_weak : ∀ (f : Nat → Nat → Bool) (d m : Nat), Pre d m → Post_gold f d m → Post_weak f d m := by
  intro f d m hpre hgold
  unfold Post_gold at hgold
  unfold Post_weak
  first | grind | (rcases hgold with ⟨h1, h2⟩; constructor <;> (try intro hx) <;> first | exact h2 (by omega) | exact h1 (by omega) | omega)

-- 5. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ (d m : Nat), Pre d m → Post_weak f_bug d m := by
  intro d m hpre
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
theorem exp79_bug_fails_gold : Pre 1 0 ∧ ¬ Post_gold f_bug 1 0 := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 7. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre 0 0 ∧ ¬ Post_unsound safeWasmStack 0 0 := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [safeWasmStack] at h; try omega; try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_gold_unique
#print axioms exp79_equiv
#print axioms exp79_gold_implies_weak
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end Exp79_security_set__security_6858__safe__73_unsafewasmstack_safe
