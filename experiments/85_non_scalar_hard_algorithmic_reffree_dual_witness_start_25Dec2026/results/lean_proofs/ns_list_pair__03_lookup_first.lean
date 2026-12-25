-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_pair__03_lookup_first
def lookup_first : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (key, val) :: t, k => if key == k then some val else lookup_first t k

def Pre (ps : List (Nat × Nat)) (k : Nat) : Prop := True
def Post_gold (f : List (Nat × Nat) → Nat → Option Nat) (ps : List (Nat × Nat)) (k : Nat) : Prop := f ps k = lookup_first ps k
def Post_equiv (f : List (Nat × Nat) → Nat → Option Nat) (ps : List (Nat × Nat)) (k : Nat) : Prop := match ps with | [] => f [] k = none | (key, val) :: t => (key = k → f ((key, val) :: t) k = some val) ∧ (key ≠ k → f ((key, val) :: t) k = lookup_first t k)
def Post_unsound (f : List (Nat × Nat) → Nat → Option Nat) (ps : List (Nat × Nat)) (k : Nat) : Prop := match ps with | [] => f [] k = none | (key, val) :: t => (key = k → f ((key, val) :: t) k = some key) ∧ (key ≠ k → f ((key, val) :: t) k = lookup_first t k)
def Post_incomplete (f : List (Nat × Nat) → Nat → Option Nat) (ps : List (Nat × Nat)) (k : Nat) : Prop := match ps with | [] => f [] k = none | (key, val) :: t => (key = k → f ((key, val) :: t) k = some val) ∧ (key > k → f ((key, val) :: t) k = lookup_first t k)

theorem exp85_gold_sound : ∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → Post_gold lookup_first ps k := by
  intro ps k _
  rfl

theorem exp85_gold_unique : ∀ (f : List (Nat × Nat) → Nat → Option Nat), (∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → Post_gold f ps k) → (∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → f ps k = lookup_first ps k) := by
  intro f h ps k hp
  exact h ps k hp

theorem exp85_equiv_iff : ∀ (f : List (Nat × Nat) → Nat → Option Nat), (∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → Post_gold f ps k) ↔ (∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → Post_equiv f ps k) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h ps k
    cases ps with
    | nil => simpa [lookup_first] using h [] k
    | cons kv t =>
      rcases kv with ⟨key, val⟩
      have h1 := h ((key, val) :: t) k
      constructor <;> intro hc <;> simpa [lookup_first, hc] using h1
  · intro h ps k
    cases ps with
    | nil => simpa [lookup_first] using h [] k
    | cons kv t =>
      rcases kv with ⟨key, val⟩
      have h1 := h ((key, val) :: t) k
      by_cases hc : key = k
      · simpa [lookup_first, hc] using h1.1 hc
      · simpa [lookup_first, hc] using h1.2 hc

theorem exp85_unsound_witness : ∃ (ps : List (Nat × Nat)) (k : Nat), Pre ps k ∧ ¬ Post_unsound lookup_first ps k := by
  refine ⟨([(2, 9)] : List (Nat × Nat)), 2, trivial, ?_⟩
  simp only [Post_unsound, lookup_first]
  decide

def f_bug_oracle (ps : List (Nat × Nat)) (k : Nat) : Option Nat := match ps with | [] => none | (key, val) :: t => if key < k then some 9 else lookup_first ((key, val) :: t) k

theorem exp85_incomplete_admits_bug : ∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → Post_incomplete f_bug_oracle ps k := by
  intro ps k _
  simp only [Post_incomplete, f_bug_oracle, lookup_first]
  try cases ps
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [lookup_first])
  all_goals (try (constructor <;> simp_all [lookup_first] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (ps : List (Nat × Nat)) (k : Nat), Pre ps k ∧ f_bug_oracle ps k ≠ lookup_first ps k := by
  refine ⟨([(1, 5)] : List (Nat × Nat)), 2, trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (ps : List (Nat × Nat)) (k : Nat), Pre ps k → Post_equiv lookup_first ps k := by
  exact (exp85_equiv_iff lookup_first).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
