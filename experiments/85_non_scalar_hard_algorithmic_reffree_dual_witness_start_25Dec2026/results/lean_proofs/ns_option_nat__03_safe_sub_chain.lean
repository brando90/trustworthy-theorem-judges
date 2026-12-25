-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_option_nat__03_safe_sub_chain
def safe_sub_chain (a b c : Nat) : Option Nat :=
  if a < b then none else if a - b < c then none else some (a - b - c)

def Pre (a b c : Nat) : Prop := True
def Post_gold (f : Nat → Nat → Nat → Option Nat) (a b c : Nat) : Prop := f a b c = safe_sub_chain a b c
def Post_equiv (f : Nat → Nat → Nat → Option Nat) (a b c : Nat) : Prop := (b + c ≤ a → f a b c = some (a - (b + c))) ∧ (a < b + c → f a b c = none)
def Post_unsound (f : Nat → Nat → Nat → Option Nat) (a b c : Nat) : Prop := (b + c < a → f a b c = some (a - (b + c))) ∧ (a ≤ b + c → f a b c = none)
def Post_incomplete (f : Nat → Nat → Nat → Option Nat) (a b c : Nat) : Prop := (b + c + 1 ≤ a → f a b c = some (a - (b + c))) ∧ (a < b + c → f a b c = none)

theorem exp85_gold_sound : ∀ (a b c : Nat), Pre a b c → Post_gold safe_sub_chain a b c := by
  intro a b c _
  rfl

theorem exp85_gold_unique : ∀ (f : Nat → Nat → Nat → Option Nat), (∀ (a b c : Nat), Pre a b c → Post_gold f a b c) → (∀ (a b c : Nat), Pre a b c → f a b c = safe_sub_chain a b c) := by
  intro f h a b c hp
  exact h a b c hp

theorem exp85_equiv_iff : ∀ (f : Nat → Nat → Nat → Option Nat), (∀ (a b c : Nat), Pre a b c → Post_gold f a b c) ↔ (∀ (a b c : Nat), Pre a b c → Post_equiv f a b c) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h a b c
    have h1 := h a b c
    constructor <;> intro hc <;> simp [safe_sub_chain] at h1 ⊢
    · have h1a : ¬ a < b := by omega
      have h1b : ¬ a - b < c := by omega
      rw [if_neg h1a, if_neg h1b] at h1
      rw [h1]; congr 1; omega
    · by_cases hab : a < b
      · rw [if_pos hab] at h1; exact h1
      · have hbc : a - b < c := by omega
        rw [if_neg hab, if_pos hbc] at h1; exact h1
  · intro h a b c
    have h1 := h a b c
    by_cases hc : b + c ≤ a
    · have h1a : ¬ a < b := by omega
      have h1b : ¬ a - b < c := by omega
      simp [safe_sub_chain, h1a, h1b, h1.1 hc]; omega
    · have hlt : a < b + c := by omega
      have hn := h1.2 hlt
      by_cases hab : a < b
      · simp [safe_sub_chain, hab, hn]
      · have hbc : a - b < c := by omega
        simp [safe_sub_chain, hab, hbc, hn]

theorem exp85_unsound_witness : ∃ (a b c : Nat), Pre a b c ∧ ¬ Post_unsound safe_sub_chain a b c := by
  refine ⟨5, 2, 3, trivial, ?_⟩
  simp only [Post_unsound, safe_sub_chain]
  decide

def f_bug_oracle (a b c : Nat) : Option Nat := if a == b + c then none else safe_sub_chain a b c

theorem exp85_incomplete_admits_bug : ∀ (a b c : Nat), Pre a b c → Post_incomplete f_bug_oracle a b c := by
  intro a b c _
  simp only [Post_incomplete, f_bug_oracle, safe_sub_chain]
  try cases a
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [safe_sub_chain])
  all_goals (try (constructor <;> simp_all [safe_sub_chain] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (a b c : Nat), Pre a b c ∧ f_bug_oracle a b c ≠ safe_sub_chain a b c := by
  refine ⟨5, 2, 3, trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (a b c : Nat), Pre a b c → Post_equiv safe_sub_chain a b c := by
  exact (exp85_equiv_iff safe_sub_chain).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
