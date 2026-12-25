-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_nat__02_dedup_adj_len
def dedup_adj_len : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a == b then 0 else 1) + dedup_adj_len (b :: t)

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop := f xs = dedup_adj_len xs
def Post_equiv (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 1 | a :: b :: t => (a ≠ b → f (a :: b :: t) = dedup_adj_len (b :: t) + 1) ∧ (a = b → f (a :: b :: t) = dedup_adj_len (b :: t))
def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 1 | a :: b :: t => f (a :: b :: t) = dedup_adj_len (b :: t) + 1
def Post_incomplete (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 1 | a :: b :: t => (a < b → f (a :: b :: t) = dedup_adj_len (b :: t) + 1) ∧ (a = b → f (a :: b :: t) = dedup_adj_len (b :: t))

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold dedup_adj_len xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = dedup_adj_len xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [dedup_adj_len] using h []
    | cons a rest =>
      cases rest with
      | nil => simpa [dedup_adj_len] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        constructor <;> intro hc <;> simp [dedup_adj_len, hc, Nat.add_comm] at h1 ⊢ <;> exact h1
  · intro h xs
    cases xs with
    | nil => simpa [dedup_adj_len] using h []
    | cons a rest =>
      cases rest with
      | nil => simpa [dedup_adj_len] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        by_cases hab : a = b
        · simpa [dedup_adj_len, hab] using h1.2 hab
        · simpa [dedup_adj_len, hab, Nat.add_comm] using h1.1 hab

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound dedup_adj_len xs := by
  refine ⟨[2, 2], trivial, ?_⟩
  simp only [Post_unsound, dedup_adj_len]
  decide

def f_bug_oracle (xs : List Nat) : Nat := match xs with | [] => 0 | [a] => 1 | a :: b :: t => if a > b then 9 else dedup_adj_len (a :: b :: t)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, dedup_adj_len]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [dedup_adj_len])
  all_goals (try (constructor <;> simp_all [dedup_adj_len] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ dedup_adj_len xs := by
  refine ⟨[3, 1], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv dedup_adj_len xs := by
  exact (exp85_equiv_iff dedup_adj_len).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
