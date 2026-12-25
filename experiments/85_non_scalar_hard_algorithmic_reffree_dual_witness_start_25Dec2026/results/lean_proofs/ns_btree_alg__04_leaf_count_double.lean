-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_btree_alg__04_leaf_count_double
inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)
  deriving DecidableEq, Repr

def btree_leaf_count : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => btree_leaf_count l + btree_leaf_count r

def leaf_count_double (t : BTree) : Nat :=
  2 * btree_leaf_count t

def Pre (t : BTree) : Prop := True
def Post_gold (f : BTree → Nat) (t : BTree) : Prop := f t = leaf_count_double t
def Post_equiv (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 2 | BTree.node l r => f (BTree.node l r) = leaf_count_double l + leaf_count_double r
def Post_unsound (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = leaf_count_double l + leaf_count_double r
def Post_incomplete (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 2 | BTree.node l r => leaf_count_double l = leaf_count_double r → f (BTree.node l r) = leaf_count_double l + leaf_count_double r

theorem exp85_gold_sound : ∀ (t : BTree), Pre t → Post_gold leaf_count_double t := by
  intro t _
  rfl

theorem exp85_gold_unique : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) → (∀ (t : BTree), Pre t → f t = leaf_count_double t) := by
  intro f h t hp
  exact h t hp

theorem exp85_equiv_iff : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) ↔ (∀ (t : BTree), Pre t → Post_equiv f t) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [leaf_count_double, btree_leaf_count] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [leaf_count_double, btree_leaf_count] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (t : BTree), Pre t ∧ ¬ Post_unsound leaf_count_double t := by
  refine ⟨(BTree.leaf 0), trivial, ?_⟩
  simp only [Post_unsound, leaf_count_double]
  decide

def f_bug_oracle (t : BTree) : Nat := match t with | BTree.leaf _ => 2 | BTree.node l r => if leaf_count_double l == leaf_count_double r then leaf_count_double l + leaf_count_double r else 0

theorem exp85_incomplete_admits_bug : ∀ (t : BTree), Pre t → Post_incomplete f_bug_oracle t := by
  intro t _
  simp only [Post_incomplete, f_bug_oracle, leaf_count_double]
  try cases t
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [leaf_count_double])
  all_goals (try (constructor <;> simp_all [leaf_count_double] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (t : BTree), Pre t ∧ f_bug_oracle t ≠ leaf_count_double t := by
  refine ⟨(BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.leaf 3)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (t : BTree), Pre t → Post_equiv leaf_count_double t := by
  exact (exp85_equiv_iff leaf_count_double).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
