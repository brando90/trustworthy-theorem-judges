-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_prod_state__05_stack_step
def stack_step (st : Nat × Nat) (push : Bool) (v : Nat) : Nat × Nat :=
  if push then (v, st.2 + 1) else if st.2 == 0 then (0, 0) else (st.1, st.2 - 1)

def Pre (st : Nat × Nat) (push : Bool) (v : Nat) : Prop := True
def Post_gold (f : Nat × Nat → Bool → Nat → Nat × Nat) (st : Nat × Nat) (push : Bool) (v : Nat) : Prop := f st push v = stack_step st push v
def Post_equiv (f : Nat × Nat → Bool → Nat → Nat × Nat) (st : Nat × Nat) (push : Bool) (v : Nat) : Prop := (push = true → f st push v = (v, st.2 + 1)) ∧ (push = false → st.2 = 0 → f st push v = (0, 0)) ∧ (push = false → st.2 > 0 → f st push v = (st.1, st.2 - 1))
def Post_unsound (f : Nat × Nat → Bool → Nat → Nat × Nat) (st : Nat × Nat) (push : Bool) (v : Nat) : Prop := (push = true → f st push v = (v, st.2 + 1)) ∧ (push = false → st.2 = 0 → f st push v = (st.1, 0)) ∧ (push = false → st.2 > 0 → f st push v = (st.1, st.2 - 1))
def Post_incomplete (f : Nat × Nat → Bool → Nat → Nat × Nat) (st : Nat × Nat) (push : Bool) (v : Nat) : Prop := (push = true → f st push v = (v, st.2 + 1)) ∧ (push = false → st.2 = 0 → f st push v = (0, 0)) ∧ (push = false → st.2 > 1 → f st push v = (st.1, st.2 - 1))

theorem exp85_gold_sound : ∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → Post_gold stack_step st push v := by
  intro st push v _
  rfl

theorem exp85_gold_unique : ∀ (f : Nat × Nat → Bool → Nat → Nat × Nat), (∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → Post_gold f st push v) → (∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → f st push v = stack_step st push v) := by
  intro f h st push v hp
  exact h st push v hp

theorem exp85_equiv_iff : ∀ (f : Nat × Nat → Bool → Nat → Nat × Nat), (∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → Post_gold f st push v) ↔ (∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → Post_equiv f st push v) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h st push v
    have h1 := h st push v
    refine ⟨fun hp => by simpa [stack_step, hp] using h1, fun hp h0 => by simpa [stack_step, hp, h0] using h1, fun hp hgt => ?_⟩
    have hne : (st.2 == 0) = false := by simp; omega
    simpa [stack_step, hp, hne] using h1
  · intro h st push v
    have ⟨h1, h2, h3⟩ := h st push v
    cases push
    · by_cases h0 : st.2 = 0
      · simpa [stack_step, h0] using h2 rfl h0
      · have hgt : st.2 > 0 := Nat.pos_of_ne_zero h0
        have hne : (st.2 == 0) = false := by simp [h0]
        simpa [stack_step, hne] using h3 rfl hgt
    · simpa [stack_step] using h1 rfl

theorem exp85_unsound_witness : ∃ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v ∧ ¬ Post_unsound stack_step st push v := by
  refine ⟨(5, 0), false, 1, trivial, ?_⟩
  simp only [Post_unsound, stack_step]
  decide

def f_bug_oracle (st : Nat × Nat) (push : Bool) (v : Nat) : Nat × Nat := if !push && st.2 == 1 then (9, 0) else stack_step st push v

theorem exp85_incomplete_admits_bug : ∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → Post_incomplete f_bug_oracle st push v := by
  intro st push v _
  simp only [Post_incomplete, f_bug_oracle, stack_step]
  try cases st
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [stack_step])
  all_goals (try (constructor <;> simp_all [stack_step] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v ∧ f_bug_oracle st push v ≠ stack_step st push v := by
  refine ⟨(5, 1), false, 1, trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (st : Nat × Nat) (push : Bool) (v : Nat), Pre st push v → Post_equiv stack_step st push v := by
  exact (exp85_equiv_iff stack_step).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
