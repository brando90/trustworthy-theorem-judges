-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_btree_alg__02_leaf_sum_inc
inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)
  deriving DecidableEq, Repr

def btree_leaf_sum : BTree → Nat
  | BTree.leaf v => v
  | BTree.node l r => btree_leaf_sum l + btree_leaf_sum r

def btree_leaf_count : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => btree_leaf_count l + btree_leaf_count r

def leaf_sum_inc : BTree → Nat
  | BTree.leaf v => v + 1
  | BTree.node l r => leaf_sum_inc l + leaf_sum_inc r

def Pre (t : BTree) : Prop := True
def Post_gold (f : BTree → Nat) (t : BTree) : Prop := f t = leaf_sum_inc t
def Post_equiv (f : BTree → Nat) (t : BTree) : Prop := f t = btree_leaf_sum t + btree_leaf_count t
def Post_unsound (f : BTree → Nat) (t : BTree) : Prop := f t = btree_leaf_sum t + 1
def Post_incomplete (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => v > 0 → f (BTree.leaf v) = btree_leaf_sum (BTree.leaf v) + btree_leaf_count (BTree.leaf v) | BTree.node l r => f (BTree.node l r) = btree_leaf_sum (BTree.node l r) + btree_leaf_count (BTree.node l r)

theorem exp85_gold_sound : ∀ (t : BTree), Pre t → Post_gold leaf_sum_inc t := by
  intro t _
  rfl

theorem exp85_gold_unique : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) → (∀ (t : BTree), Pre t → f t = leaf_sum_inc t) := by
  intro f h t hp
  exact h t hp

theorem exp85_equiv_iff : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) ↔ (∀ (t : BTree), Pre t → Post_equiv f t) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  have hls : ∀ t : BTree, leaf_sum_inc t = btree_leaf_sum t + btree_leaf_count t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [leaf_sum_inc, btree_leaf_sum, btree_leaf_count, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> simpa [hls] using h t

theorem exp85_unsound_witness : ∃ (t : BTree), Pre t ∧ ¬ Post_unsound leaf_sum_inc t := by
  refine ⟨(BTree.node (BTree.leaf 1) (BTree.leaf 2)), trivial, ?_⟩
  simp only [Post_unsound, leaf_sum_inc]
  decide

def f_bug_oracle (t : BTree) : Nat := match t with | BTree.leaf 0 => 9 | _ => btree_leaf_sum t + btree_leaf_count t

theorem exp85_incomplete_admits_bug : ∀ (t : BTree), Pre t → Post_incomplete f_bug_oracle t := by
  intro t _
  simp only [Post_incomplete, f_bug_oracle, leaf_sum_inc]
  try cases t
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [leaf_sum_inc])
  all_goals (try (constructor <;> simp_all [leaf_sum_inc] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (t : BTree), Pre t ∧ f_bug_oracle t ≠ leaf_sum_inc t := by
  refine ⟨(BTree.leaf 0), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (t : BTree), Pre t → Post_equiv leaf_sum_inc t := by
  exact (exp85_equiv_iff leaf_sum_inc).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
