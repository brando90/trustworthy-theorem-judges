-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_pair__02_rle_total_len
def rle_total_len : List (Nat × Nat) → Nat
  | [] => 0
  | (_, c) :: t => c + rle_total_len t

def Pre (ps : List (Nat × Nat)) : Prop := True
def Post_gold (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := f ps = rle_total_len ps
def Post_equiv (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | p :: t => f (p :: t) = rle_total_len t + p.2
def Post_unsound (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | p :: t => f (p :: t) = rle_total_len t + p.1
def Post_incomplete (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (a, 0) :: t => f ((a, 0) :: t) = f ((a, 0) :: t) | p :: t => f (p :: t) = rle_total_len t + p.2

theorem exp85_gold_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_gold rle_total_len ps := by
  intro ps _
  rfl

theorem exp85_gold_unique : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) → (∀ (ps : List (Nat × Nat)), Pre ps → f ps = rle_total_len ps) := by
  intro f h ps hp
  exact h ps hp

theorem exp85_equiv_iff : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) ↔ (∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv f ps) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h ps <;> cases ps with
  | nil => simpa [rle_total_len] using h []
  | cons ab t => rcases ab with ⟨a, b⟩; have h1 := h ((a, b) :: t); simp [rle_total_len] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (ps : List (Nat × Nat)), Pre ps ∧ ¬ Post_unsound rle_total_len ps := by
  refine ⟨([(7, 2)] : List (Nat × Nat)), trivial, ?_⟩
  simp only [Post_unsound, rle_total_len]
  decide

def f_bug_oracle (ps : List (Nat × Nat)) : Nat := match ps with | [] => 0 | (_, 0) :: _ => 9 | p :: t => rle_total_len t + p.2

theorem exp85_incomplete_admits_bug : ∀ (ps : List (Nat × Nat)), Pre ps → Post_incomplete f_bug_oracle ps := by
  intro ps _
  simp only [Post_incomplete, f_bug_oracle, rle_total_len]
  try cases ps
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [rle_total_len])
  all_goals (try (constructor <;> simp_all [rle_total_len] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (ps : List (Nat × Nat)), Pre ps ∧ f_bug_oracle ps ≠ rle_total_len ps := by
  refine ⟨([(1, 0)] : List (Nat × Nat)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv rle_total_len ps := by
  exact (exp85_equiv_iff rle_total_len).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
