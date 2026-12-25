-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_nat__05_sum_drop_last
def sum_drop_last : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => a + sum_drop_last (b :: t)

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop := f xs = sum_drop_last xs
def Post_equiv (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => f (a :: b :: t) = sum_drop_last (b :: t) + a
def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = a | a :: b :: t => f (a :: b :: t) = sum_drop_last (b :: t) + a
def Post_incomplete (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | 0 :: b :: t => f (0 :: b :: t) = f (0 :: b :: t) | a :: b :: t => f (a :: b :: t) = sum_drop_last (b :: t) + a

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold sum_drop_last xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = sum_drop_last xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [sum_drop_last] using h []
  | cons a r =>
    cases r with
    | nil => simpa [sum_drop_last] using h [a]
    | cons b t => have h1 := h (a :: b :: t); simp [sum_drop_last, Nat.add_comm] at h1 ⊢; exact h1

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound sum_drop_last xs := by
  refine ⟨[4], trivial, ?_⟩
  simp only [Post_unsound, sum_drop_last]
  decide

def f_bug_oracle (xs : List Nat) : Nat := match xs with | [] => 0 | [_] => 0 | 0 :: _ :: _ => 9 | a :: b :: t => sum_drop_last (b :: t) + a

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, sum_drop_last]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [sum_drop_last])
  all_goals (try (constructor <;> simp_all [sum_drop_last] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ sum_drop_last xs := by
  refine ⟨[0, 2], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv sum_drop_last xs := by
  exact (exp85_equiv_iff sum_drop_last).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
