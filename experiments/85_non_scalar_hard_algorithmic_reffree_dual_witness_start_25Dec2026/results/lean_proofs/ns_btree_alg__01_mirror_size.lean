-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_btree_alg__01_mirror_size
inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)
  deriving DecidableEq, Repr

def btree_size : BTree → Nat
  | BTree.leaf _ => 1
  | BTree.node l r => 1 + btree_size l + btree_size r

def btree_mirror : BTree → BTree
  | BTree.leaf v => BTree.leaf v
  | BTree.node l r => BTree.node (btree_mirror r) (btree_mirror l)

def mirror_size (t : BTree) : Nat :=
  btree_size (btree_mirror t)

def Pre (t : BTree) : Prop := True
def Post_gold (f : BTree → Nat) (t : BTree) : Prop := f t = mirror_size t
def Post_equiv (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => f (BTree.node l r) = btree_size l + btree_size r + 1
def Post_unsound (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 0 | BTree.node l r => f (BTree.node l r) = btree_size l + btree_size r + 1
def Post_incomplete (f : BTree → Nat) (t : BTree) : Prop := match t with | BTree.leaf v => f (BTree.leaf v) = 1 | BTree.node l r => btree_size l = btree_size r → f (BTree.node l r) = btree_size l + btree_size r + 1

theorem exp85_gold_sound : ∀ (t : BTree), Pre t → Post_gold mirror_size t := by
  intro t _
  rfl

theorem exp85_gold_unique : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) → (∀ (t : BTree), Pre t → f t = mirror_size t) := by
  intro f h t hp
  exact h t hp

theorem exp85_equiv_iff : ∀ (f : BTree → Nat), (∀ (t : BTree), Pre t → Post_gold f t) ↔ (∀ (t : BTree), Pre t → Post_equiv f t) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  have hms : ∀ t : BTree, btree_size (btree_mirror t) = btree_size t := by
    intro t; induction t with
    | leaf v => rfl
    | node l r ihl ihr => simp [btree_mirror, btree_size, ihl, ihr]; omega
  intro f
  constructor <;> intro h t <;> cases t with
  | leaf v => simpa [mirror_size, btree_mirror, btree_size] using h (BTree.leaf v)
  | node l r => have h1 := h (BTree.node l r); simp [mirror_size, hms, btree_size] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (t : BTree), Pre t ∧ ¬ Post_unsound mirror_size t := by
  refine ⟨(BTree.leaf 2), trivial, ?_⟩
  simp only [Post_unsound, mirror_size]
  decide

def f_bug_oracle (t : BTree) : Nat := match t with | BTree.leaf _ => 1 | BTree.node l r => if btree_size l == btree_size r then btree_size l + btree_size r + 1 else 0

theorem exp85_incomplete_admits_bug : ∀ (t : BTree), Pre t → Post_incomplete f_bug_oracle t := by
  intro t _
  simp only [Post_incomplete, f_bug_oracle, mirror_size]
  try cases t
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [mirror_size])
  all_goals (try (constructor <;> simp_all [mirror_size] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (t : BTree), Pre t ∧ f_bug_oracle t ≠ mirror_size t := by
  refine ⟨(BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.leaf 3)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (t : BTree), Pre t → Post_equiv mirror_size t := by
  exact (exp85_equiv_iff mirror_size).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
