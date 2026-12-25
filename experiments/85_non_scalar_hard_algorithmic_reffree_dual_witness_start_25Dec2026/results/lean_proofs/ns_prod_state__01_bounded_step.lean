-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_prod_state__01_bounded_step
def bounded_step (p : Nat × Nat) : Nat × Nat :=
  let na := p.1 + 2
  if na > 10 then (10, p.2 + 1) else (na, p.2)

def Pre (p : Nat × Nat) : Prop := True
def Post_gold (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := f p = bounded_step p
def Post_equiv (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := (f p).1 = min 10 (p.1 + 2) ∧ (p.1 ≥ 9 → (f p).2 = p.2 + 1) ∧ (p.1 ≤ 8 → (f p).2 = p.2)
def Post_unsound (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := (f p).1 = min 10 (p.1 + 2) ∧ (p.1 ≥ 8 → (f p).2 = p.2 + 1) ∧ (p.1 ≤ 7 → (f p).2 = p.2)
def Post_incomplete (f : Nat × Nat → Nat × Nat) (p : Nat × Nat) : Prop := (f p).1 = min 10 (p.1 + 2) ∧ (p.1 ≥ 10 → (f p).2 = p.2 + 1) ∧ (p.1 ≤ 8 → (f p).2 = p.2)

theorem exp85_gold_sound : ∀ (p : Nat × Nat), Pre p → Post_gold bounded_step p := by
  intro p _
  rfl

theorem exp85_gold_unique : ∀ (f : Nat × Nat → Nat × Nat), (∀ (p : Nat × Nat), Pre p → Post_gold f p) → (∀ (p : Nat × Nat), Pre p → f p = bounded_step p) := by
  intro f h p hp
  exact h p hp

theorem exp85_equiv_iff : ∀ (f : Nat × Nat → Nat × Nat), (∀ (p : Nat × Nat), Pre p → Post_gold f p) ↔ (∀ (p : Nat × Nat), Pre p → Post_equiv f p) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h p
    have h1 := h p
    rcases p with ⟨a, b⟩
    by_cases hc : a + 2 > 10
    · simp [bounded_step, hc] at h1; rw [h1]; refine ⟨by omega, fun _ => rfl, fun hle => by omega⟩
    · simp [bounded_step, hc] at h1; rw [h1]; refine ⟨by omega, fun hge => by omega, fun _ => rfl⟩
  · intro h p
    have ⟨h1, h2, h3⟩ := h p
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · by_cases hc : a + 2 > 10 <;> simp [bounded_step, hc] at h1 ⊢ <;> omega
    · by_cases hc : a + 2 > 10
      · have := h2 (by omega); simp [bounded_step, hc]; exact this
      · have := h3 (by omega); simp [bounded_step, hc]; exact this

theorem exp85_unsound_witness : ∃ (p : Nat × Nat), Pre p ∧ ¬ Post_unsound bounded_step p := by
  refine ⟨(8, 0), trivial, ?_⟩
  simp only [Post_unsound, bounded_step]
  decide

def f_bug_oracle (p : Nat × Nat) : Nat × Nat := if p.1 == 9 then (10, p.2) else bounded_step p

theorem exp85_incomplete_admits_bug : ∀ (p : Nat × Nat), Pre p → Post_incomplete f_bug_oracle p := by
  intro p _
  simp only [Post_incomplete, f_bug_oracle, bounded_step]
  try cases p
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [bounded_step])
  all_goals (try (constructor <;> simp_all [bounded_step] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (p : Nat × Nat), Pre p ∧ f_bug_oracle p ≠ bounded_step p := by
  refine ⟨(9, 0), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (p : Nat × Nat), Pre p → Post_equiv bounded_step p := by
  exact (exp85_equiv_iff bounded_step).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
