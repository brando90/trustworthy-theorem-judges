-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_option_nat__05_opt_max_or
def opt_max_or (o1 o2 : Option Nat) : Option Nat :=
  match o1, o2 with
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≥ b then a else b)

def Pre (o1 o2 : Option Nat) : Prop := True
def Post_gold (f : Option Nat → Option Nat → Option Nat) (o1 o2 : Option Nat) : Prop := f o1 o2 = opt_max_or o1 o2
def Post_equiv (f : Option Nat → Option Nat → Option Nat) (o1 o2 : Option Nat) : Prop := match o1, o2 with | none, y => f none y = y | some a, none => f (some a) none = some a | some a, some b => f (some a) (some b) = some (max b a)
def Post_unsound (f : Option Nat → Option Nat → Option Nat) (o1 o2 : Option Nat) : Prop := match o1, o2 with | none, y => f none y = none | some a, none => f (some a) none = some a | some a, some b => f (some a) (some b) = some (max b a)
def Post_incomplete (f : Option Nat → Option Nat → Option Nat) (o1 o2 : Option Nat) : Prop := match o1, o2 with | none, y => f none y = y | some a, none => f (some a) none = some a | some a, some b => a ≥ b → f (some a) (some b) = some (max b a)

theorem exp85_gold_sound : ∀ (o1 o2 : Option Nat), Pre o1 o2 → Post_gold opt_max_or o1 o2 := by
  intro o1 o2 _
  rfl

theorem exp85_gold_unique : ∀ (f : Option Nat → Option Nat → Option Nat), (∀ (o1 o2 : Option Nat), Pre o1 o2 → Post_gold f o1 o2) → (∀ (o1 o2 : Option Nat), Pre o1 o2 → f o1 o2 = opt_max_or o1 o2) := by
  intro f h o1 o2 hp
  exact h o1 o2 hp

theorem exp85_equiv_iff : ∀ (f : Option Nat → Option Nat → Option Nat), (∀ (o1 o2 : Option Nat), Pre o1 o2 → Post_gold f o1 o2) ↔ (∀ (o1 o2 : Option Nat), Pre o1 o2 → Post_equiv f o1 o2) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h o1 o2 <;> cases o1 <;> cases o2
  · simpa [opt_max_or] using h none none
  · simpa [opt_max_or] using h none (some _)
  · simpa [opt_max_or] using h (some _) none
  · rename_i a b; have h1 := h (some a) (some b); by_cases hab : a ≥ b <;> simp [opt_max_or, hab] at h1 ⊢ <;> rw [h1] <;> congr 1 <;> omega
  · simpa [opt_max_or] using h none none
  · simpa [opt_max_or] using h none (some _)
  · simpa [opt_max_or] using h (some _) none
  · rename_i a b; have h1 := h (some a) (some b); by_cases hab : a ≥ b <;> simp [opt_max_or, hab] at h1 ⊢ <;> rw [h1] <;> congr 1 <;> omega

theorem exp85_unsound_witness : ∃ (o1 o2 : Option Nat), Pre o1 o2 ∧ ¬ Post_unsound opt_max_or o1 o2 := by
  refine ⟨none, (some 4), trivial, ?_⟩
  simp only [Post_unsound, opt_max_or]
  decide

def f_bug_oracle (o1 o2 : Option Nat) : Option Nat := match o1, o2 with | none, y => y | some a, none => some a | some a, some b => if a ≥ b then some a else none

theorem exp85_incomplete_admits_bug : ∀ (o1 o2 : Option Nat), Pre o1 o2 → Post_incomplete f_bug_oracle o1 o2 := by
  intro o1 o2 _
  simp only [Post_incomplete, f_bug_oracle, opt_max_or]
  try cases o1
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [opt_max_or])
  all_goals (try (constructor <;> simp_all [opt_max_or] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (o1 o2 : Option Nat), Pre o1 o2 ∧ f_bug_oracle o1 o2 ≠ opt_max_or o1 o2 := by
  refine ⟨(some 2), (some 5), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (o1 o2 : Option Nat), Pre o1 o2 → Post_equiv opt_max_or o1 o2 := by
  exact (exp85_equiv_iff opt_max_or).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
