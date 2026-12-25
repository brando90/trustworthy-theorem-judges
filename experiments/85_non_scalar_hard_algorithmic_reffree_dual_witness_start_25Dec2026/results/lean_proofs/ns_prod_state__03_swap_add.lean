-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_prod_state__03_swap_add
def swap_add (p : Nat × Nat) : Nat × Nat :=
  if p.1 > p.2 then (p.2, p.1 + 1) else (p.1, p.2 + 1)

def Pre (p : Nat × Nat) : Prop := True
def Post_gold (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := f p = swap_add p
def Post_equiv (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := (f p).1 = min p.2 p.1 ∧ (f p).2 = max p.2 p.1 + 1
def Post_unsound (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := (f p).1 = min p.2 p.1 ∧ (f p).2 = max p.2 p.1
def Post_incomplete (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := (f p).1 = min p.2 p.1 ∧ (p.1 ≤ p.2 → (f p).2 = max p.2 p.1 + 1)

theorem exp85_gold_sound : ∀ (p : Nat × Nat), Pre p → Post_gold swap_add p := by
  intro p _
  rfl

theorem exp85_gold_unique : ∀ (f : Nat × Nat → Nat × Nat), (∀ (p : Nat × Nat), Pre p → Post_gold f p) → (∀ (p : Nat × Nat), Pre p → f p = swap_add p) := by
  intro f h p hp
  exact h p hp

theorem exp85_equiv_iff : ∀ (f : Nat × Nat → Nat × Nat), (∀ (p : Nat × Nat), Pre p → Post_gold f p) ↔ (∀ (p : Nat × Nat), Pre p → Post_equiv f p) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h p
    have h1 := h p; rcases p with ⟨a, b⟩
    by_cases hc : a > b <;> simp [swap_add, hc] at h1 <;> rw [h1] <;> constructor <;> omega
  · intro h p
    have ⟨h1, h2⟩ := h p; rcases p with ⟨a, b⟩
    apply Prod.ext <;> (by_cases hc : a > b <;> simp [swap_add, hc] at h1 h2 ⊢ <;> omega)

theorem exp85_unsound_witness : ∃ (p : Nat × Nat), Pre p ∧ ¬ Post_unsound swap_add p := by
  refine ⟨(3, 1), trivial, ?_⟩
  simp only [Post_unsound, swap_add]
  decide

def f_bug_oracle (p : Nat × Nat) : Nat × Nat := if p.1 ≤ p.2 then (p.1, p.2 + 1) else (p.2, 0)

theorem exp85_incomplete_admits_bug : ∀ (p : Nat × Nat), Pre p → Post_incomplete f_bug_oracle p := by
  intro p _
  simp only [Post_incomplete, f_bug_oracle, swap_add]
  try cases p
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [swap_add])
  all_goals (try (constructor <;> simp_all [swap_add] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (p : Nat × Nat), Pre p ∧ f_bug_oracle p ≠ swap_add p := by
  refine ⟨(5, 2), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (p : Nat × Nat), Pre p → Post_equiv swap_add p := by
  exact (exp85_equiv_iff swap_add).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
