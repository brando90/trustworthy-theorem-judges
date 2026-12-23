-- Exp 70 Lean 4.22.0 verification for T1_list_order_03_filter_thresh
namespace T1_list_order_03_filter_thresh_A
def prog (k : Nat) (xs : List Nat) : List Nat := xs.filter (fun x => decide (x ≥ k))
theorem thm_AA : ∀ k : Nat, k ∈ prog k [k, k + 1] := by
  intro k; simp [prog]
theorem thm_not_AB : ¬ (∀ k : Nat, k ∉ prog k [k, k + 1]) := by
  intro h; have h0 := h 0; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T1_list_order_03_filter_thresh_A

namespace T1_list_order_03_filter_thresh_B
def prog (k : Nat) (xs : List Nat) : List Nat := xs.filter (fun x => decide (x > k))
theorem thm_BB : ∀ k : Nat, k ∉ prog k [k, k + 1] := by
  intro k; simp [prog]
theorem thm_not_BA : ¬ (∀ k : Nat, k ∈ prog k [k, k + 1]) := by
  intro h; have h0 := h 0; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T1_list_order_03_filter_thresh_B
