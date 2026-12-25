-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_pair__05_max_width
def max_width : List (Nat × Nat) → Nat
  | [] => 0
  | (lo, hi) :: t => max (hi - lo) (max_width t)

def Pre (ps : List (Nat × Nat)) : Prop := True
def Post_gold (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := f ps = max_width ps
def Post_equiv (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (lo, hi) :: t => f ((lo, hi) :: t) = max (max_width t) (hi - lo)
def Post_unsound (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (lo, hi) :: t => f ((lo, hi) :: t) = max (max_width t) (lo - hi)
def Post_incomplete (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (0, hi) :: t => f ((0, hi) :: t) = f ((0, hi) :: t) | (lo, hi) :: t => f ((lo, hi) :: t) = max (max_width t) (hi - lo)

theorem exp85_gold_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_gold max_width ps := by
  intro ps _
  rfl

theorem exp85_gold_unique : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) → (∀ (ps : List (Nat × Nat)), Pre ps → f ps = max_width ps) := by
  intro f h ps hp
  exact h ps hp

theorem exp85_equiv_iff : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) ↔ (∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv f ps) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h ps <;> cases ps with
  | nil => simpa [max_width] using h []
  | cons lh t => rcases lh with ⟨lo, hi⟩; have h1 := h ((lo, hi) :: t); simp [max_width] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (ps : List (Nat × Nat)), Pre ps ∧ ¬ Post_unsound max_width ps := by
  refine ⟨([(1, 5)] : List (Nat × Nat)), trivial, ?_⟩
  simp only [Post_unsound, max_width]
  decide

def f_bug_oracle (ps : List (Nat × Nat)) : Nat := match ps with | [] => 0 | (0, _) :: _ => 9 | (lo, hi) :: t => max (max_width t) (hi - lo)

theorem exp85_incomplete_admits_bug : ∀ (ps : List (Nat × Nat)), Pre ps → Post_incomplete f_bug_oracle ps := by
  intro ps _
  simp only [Post_incomplete, f_bug_oracle, max_width]
  try cases ps
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [max_width])
  all_goals (try (constructor <;> simp_all [max_width] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (ps : List (Nat × Nat)), Pre ps ∧ f_bug_oracle ps ≠ max_width ps := by
  refine ⟨([(0, 4)] : List (Nat × Nat)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv max_width ps := by
  exact (exp85_equiv_iff max_width).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
