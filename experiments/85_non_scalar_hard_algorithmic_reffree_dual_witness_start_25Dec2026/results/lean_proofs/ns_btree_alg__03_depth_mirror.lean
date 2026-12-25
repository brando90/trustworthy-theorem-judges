-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_btree_alg__03_depth_mirror
inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)
  deriving DecidableEq, Repr

def btree_depth : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => 1 + max (btree_depth l) (btree_depth r)

def btree_mirror : BTree → BTree
  | BTree.leaf v => BTree.leaf v
  | BTree.node l r => BTree.node (btree_mirror r) (btree_mirror l)

def depth_mirror (t : BTree) : Nat :=
  btree_depth (btree_mirror t)

def Pre (t : BTree) : Prop := True
def Post_gold (f : BTree → Nat) (t : BTree) : Prop := f t = depth_mirror t
def Post_equiv (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = max (btree_depth l) (btree_depth r) + 1
def Post_unsound (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = min (btree_depth l) (btree_depth r) + 1
def Post_incomplete (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => btree_depth l = btree_depth r → f (BTree.node l r) = max (btree_depth l) (btree_depth r) + 1

theorem exp85_gold_sound : ∀ (t : BTree), Pre t → Post_gold depth_mirror t := by
  intro t _
  rfl

theorem exp85_gold_unique : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) → (∀ (t : BTree), Pre t → f t = depth_mirror t) := by
  intro f h t hp
  exact h t hp

theorem exp85_equiv_iff : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) ↔ (∀ (t : BTree), Pre t → Post_equiv f t) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  have hdm : ∀ t : BTree, btree_depth (btree_mirror t) = btree_depth t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [btree_mirror, btree_depth, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [depth_mirror, btree_mirror, btree_depth] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [depth_mirror, hdm, btree_depth] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (t : BTree), Pre t ∧ ¬ Post_unsound depth_mirror t := by
  refine ⟨(BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.leaf 3)), trivial, ?_⟩
  simp only [Post_unsound, depth_mirror]
  decide

def f_bug_oracle (t : BTree) : Nat := match t with | BTree.leaf _ => 1 | BTree.node l r => if btree_depth l == btree_depth r then max (btree_depth l) (btree_depth r) + 1 else 0

theorem exp85_incomplete_admits_bug : ∀ (t : BTree), Pre t → Post_incomplete f_bug_oracle t := by
  intro t _
  simp only [Post_incomplete, f_bug_oracle, depth_mirror]
  try cases t
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [depth_mirror])
  all_goals (try (constructor <;> simp_all [depth_mirror] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (t : BTree), Pre t ∧ f_bug_oracle t ≠ depth_mirror t := by
  refine ⟨(BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.leaf 3)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (t : BTree), Pre t → Post_equiv depth_mirror t := by
  exact (exp85_equiv_iff depth_mirror).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
