-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_nat__01_prefix_last
def prefix_last (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x) 0

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop := f xs = prefix_last xs
def Post_equiv (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | h :: t => f (h :: t) = h + prefix_last t
def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 1 | h :: t => f (h :: t) = h + prefix_last t
def Post_incomplete (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | 0 :: t => f (0 :: t) = f (0 :: t) | h :: t => f (h :: t) = h + prefix_last t

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold prefix_last xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = prefix_last xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs
    cases xs with
    | nil =>
      have h0 := h []
      simpa [prefix_last] using h0
    | cons a t =>
      have h1 := h (a :: t)
      have hfold : ∀ (l : List Nat) (init : Nat), l.foldl (fun acc x => acc + x) init = init + l.foldl (fun acc x => acc + x) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons b bs ih => intro init; simp [List.foldl, ih (init + b), ih b, Nat.add_assoc]
      simpa [prefix_last, List.foldl, hfold t a] using h1
  · intro h xs
    cases xs with
    | nil => simpa [prefix_last] using h []
    | cons a t =>
      have hfold : ∀ (l : List Nat) (init : Nat), l.foldl (fun acc x => acc + x) init = init + l.foldl (fun acc x => acc + x) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons b bs ih => intro init; simp [List.foldl, ih (init + b), ih b, Nat.add_assoc]
      simpa [prefix_last, List.foldl, hfold t a] using h (a :: t)

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound prefix_last xs := by
  refine ⟨[], trivial, ?_⟩
  simp only [Post_unsound, prefix_last]
  decide

def f_bug_oracle (xs : List Nat) : Nat := match xs with | [] => 0 | 0 :: _ => 9 | h :: t => h + prefix_last t

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, prefix_last]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [prefix_last])
  all_goals (try (constructor <;> simp_all [prefix_last] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ prefix_last xs := by
  refine ⟨[0, 2], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv prefix_last xs := by
  exact (exp85_equiv_iff prefix_last).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
