-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_pair__01_pair_sum_total
def pair_sum_total : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: t => (a + b) + pair_sum_total t

def Pre (ps : List (Nat × Nat)) : Prop := True
def Post_gold (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := f ps = pair_sum_total ps
def Post_equiv (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (a, b) :: t => f ((a, b) :: t) = pair_sum_total t + b + a
def Post_unsound (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (a, b) :: t => f ((a, b) :: t) = pair_sum_total t + a
def Post_incomplete (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (0, b) :: t => f ((0, b) :: t) = f ((0, b) :: t) | (a, b) :: t => f ((a, b) :: t) = pair_sum_total t + b + a

theorem exp85_gold_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_gold pair_sum_total ps := by
  intro ps _
  rfl

theorem exp85_gold_unique : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) → (∀ (ps : List (Nat × Nat)), Pre ps → f ps = pair_sum_total ps) := by
  intro f h ps hp
  exact h ps hp

theorem exp85_equiv_iff : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) ↔ (∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv f ps) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h ps <;> cases ps with
  | nil => simpa [pair_sum_total] using h []
  | cons ab t => rcases ab with ⟨a, b⟩; have h1 := h ((a, b) :: t); simp [pair_sum_total] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (ps : List (Nat × Nat)), Pre ps ∧ ¬ Post_unsound pair_sum_total ps := by
  refine ⟨([(1, 3)] : List (Nat × Nat)), trivial, ?_⟩
  simp only [Post_unsound, pair_sum_total]
  decide

def f_bug_oracle (ps : List (Nat × Nat)) : Nat := match ps with | [] => 0 | (0, _) :: _ => 9 | (a, b) :: t => pair_sum_total t + b + a

theorem exp85_incomplete_admits_bug : ∀ (ps : List (Nat × Nat)), Pre ps → Post_incomplete f_bug_oracle ps := by
  intro ps _
  simp only [Post_incomplete, f_bug_oracle, pair_sum_total]
  try cases ps
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [pair_sum_total])
  all_goals (try (constructor <;> simp_all [pair_sum_total] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (ps : List (Nat × Nat)), Pre ps ∧ f_bug_oracle ps ≠ pair_sum_total ps := by
  refine ⟨([(0, 2)] : List (Nat × Nat)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv pair_sum_total ps := by
  exact (exp85_equiv_iff pair_sum_total).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
