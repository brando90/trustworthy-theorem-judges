-- Experiment 81 Task 25: hypervisor_set_real__my_iotlb_mapping_offset_real (hypervisor)
def iotlbMappingOffset (srcBase tgtBase len iova : Nat) : Nat := if srcBase ≤ iova ∧ iova < srcBase + len then tgtBase + (iova - srcBase) else 0

def f_bug (s t l i : Nat) := if s + 5 ≤ i ∧ i < s + l then t + (i - s) else 0

def Pre (s t l i : Nat) : Prop := s ≤ 4096 ∧ t ≤ 4096 ∧ l ≤ 4096 ∧ i ≤ 8192
def Post_gold (f : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat) : Prop := (s ≤ i ∧ i + 1 ≤ s + l → f s t l i = t + (i - s)) ∧ (i + 1 ≤ s ∨ s + l ≤ i → f s t l i = 0)
def Post_rewrite (f : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat) : Prop := (l + s ≤ i ∨ i + 1 ≤ s → f s t l i = 0) ∧ (i + 1 ≤ l + s ∧ s ≤ i → f s t l i = (i - s) + t)
def Post_weak (f : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat) : Prop := (s + l ≤ i ∨ i + 1 ≤ s → f s t l i = 0) ∧ (s + 5 ≤ i ∧ i + 1 ≤ s + l → f s t l i = t + (i - s))
def Post_unsound (f : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat) : Prop := (s + l ≤ i ∨ i + 1 ≤ s → f s t l i = 0) ∧ (s ≤ i ∧ i ≤ s + l → f s t l i = t + (i - s))

theorem exp81_gold_sound : ∀ (s t l i : Nat), Pre s t l i → Post_gold iotlbMappingOffset s t l i := by
  intro s t l i hpre
  simp only [iotlbMappingOffset, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases s)
    all_goals (try cases i)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat), Pre s t l i → Post_gold g s t l i → g s t l i = iotlbMappingOffset s t l i := by
  intro g s t l i hpre hpost
  simp only [iotlbMappingOffset, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g s t l i <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat), Pre s t l i → (Post_gold g s t l i ↔ Post_rewrite g s t l i) := by
  intro g s t l i hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : Nat → Nat → Nat → Nat → Nat) (s t l i : Nat), Pre s t l i → Post_gold g s t l i → Post_weak g s t l i := by
  intro g s t l i hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ (s t l i : Nat), Pre s t l i → Post_weak f_bug s t l i := by
  intro s t l i hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases s)
    all_goals (try cases i)
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre 10 100 10 12 ∧ f_bug 10 100 10 12 ≠ iotlbMappingOffset 10 100 10 12 := by
  dsimp only [Pre, f_bug, iotlbMappingOffset]
  decide

theorem exp81_unsound_cex : Pre 10 100 10 20 ∧ ¬ Post_unsound iotlbMappingOffset 10 100 10 20 := by
  dsimp only [Pre, Post_unsound, iotlbMappingOffset]
  decide

theorem exp81_diff_0 : iotlbMappingOffset 0 0 0 0 = 0 := by decide
theorem exp81_diff_1 : iotlbMappingOffset 1 1 1 1 = 1 := by decide
theorem exp81_diff_2 : iotlbMappingOffset 10 10 10 10 = 10 := by decide
theorem exp81_diff_3 : iotlbMappingOffset 100 100 100 100 = 100 := by decide
theorem exp81_diff_4 : iotlbMappingOffset 4096 4096 4096 8192 = 0 := by decide
theorem exp81_diff_5 : iotlbMappingOffset 0 0 0 0 = 0 := by decide
theorem exp81_diff_6 : iotlbMappingOffset 1 1 1 1 = 1 := by decide
theorem exp81_diff_7 : iotlbMappingOffset 10 10 10 10 = 10 := by decide
theorem exp81_diff_8 : iotlbMappingOffset 100 100 100 100 = 100 := by decide
theorem exp81_diff_9 : iotlbMappingOffset 4096 4096 4096 8192 = 0 := by decide
theorem exp81_diff_10 : iotlbMappingOffset 3099 838 763 1457 = 0 := by decide
theorem exp81_diff_11 : iotlbMappingOffset 3934 668 2044 4313 = 1047 := by decide
theorem exp81_diff_12 : iotlbMappingOffset 1304 743 3750 5698 = 0 := by decide
theorem exp81_diff_13 : iotlbMappingOffset 878 3633 580 3835 = 0 := by decide
theorem exp81_diff_14 : iotlbMappingOffset 751 2442 3541 7647 = 0 := by decide
theorem exp81_diff_15 : iotlbMappingOffset 1501 3170 3675 2168 = 3837 := by decide
theorem exp81_diff_16 : iotlbMappingOffset 3113 3408 2447 6452 = 0 := by decide
theorem exp81_diff_17 : iotlbMappingOffset 3136 2759 1616 5736 = 0 := by decide
theorem exp81_diff_18 : iotlbMappingOffset 2125 1722 797 7269 = 0 := by decide
theorem exp81_diff_19 : iotlbMappingOffset 236 2624 461 7072 = 0 := by decide

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
