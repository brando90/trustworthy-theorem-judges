-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_option_nat__04_safe_div_mod
def safe_div_mod (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b + a % b)

def Pre (a b : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Option Nat) (a b : Nat) : Prop := f a b = safe_div_mod a b
def Post_equiv (f : Nat → Nat → Option Nat) (a b : Nat) : Prop := (b = 0 → f a b = none) ∧ (b > 0 → f a b = some (a % b + a / b))
def Post_unsound (f : Nat → Nat → Option Nat) (a b : Nat) : Prop := (b = 0 → f a b = some 0) ∧ (b > 0 → f a b = some (a % b + a / b))
def Post_incomplete (f : Nat → Nat → Option Nat) (a b : Nat) : Prop := (b = 0 → f a b = none) ∧ (b > 1 → f a b = some (a % b + a / b))

theorem exp85_gold_sound : ∀ (a b : Nat), Pre a b → Post_gold safe_div_mod a b := by
  intro a b _
  rfl

theorem exp85_gold_unique : ∀ (f : Nat → Nat → Option Nat), (∀ (a b : Nat), Pre a b → Post_gold f a b) → (∀ (a b : Nat), Pre a b → f a b = safe_div_mod a b) := by
  intro f h a b hp
  exact h a b hp

theorem exp85_equiv_iff : ∀ (f : Nat → Nat → Option Nat), (∀ (a b : Nat), Pre a b → Post_gold f a b) ↔ (∀ (a b : Nat), Pre a b → Post_equiv f a b) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h a b
    have h1 := h a b
    constructor <;> intro hb
    · simpa [safe_div_mod, hb] using h1
    · have hne : (b == 0) = false := by simp; omega
      simpa [safe_div_mod, hne, Nat.add_comm] using h1
  · intro h a b
    have h1 := h a b
    by_cases hb : b = 0
    · simpa [safe_div_mod, hb] using h1.1 hb
    · have hgt : b > 0 := Nat.pos_of_ne_zero hb
      have hne : (b == 0) = false := by simp [hb]
      simpa [safe_div_mod, hne, Nat.add_comm] using h1.2 hgt

theorem exp85_unsound_witness : ∃ (a b : Nat), Pre a b ∧ ¬ Post_unsound safe_div_mod a b := by
  refine ⟨7, 0, trivial, ?_⟩
  simp only [Post_unsound, safe_div_mod]
  decide

def f_bug_oracle (a b : Nat) : Option Nat := if b == 1 then none else safe_div_mod a b

theorem exp85_incomplete_admits_bug : ∀ (a b : Nat), Pre a b → Post_incomplete f_bug_oracle a b := by
  intro a b _
  simp only [Post_incomplete, f_bug_oracle, safe_div_mod]
  try cases a
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [safe_div_mod])
  all_goals (try (constructor <;> simp_all [safe_div_mod] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (a b : Nat), Pre a b ∧ f_bug_oracle a b ≠ safe_div_mod a b := by
  refine ⟨7, 1, trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (a b : Nat), Pre a b → Post_equiv safe_div_mod a b := by
  exact (exp85_equiv_iff safe_div_mod).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
