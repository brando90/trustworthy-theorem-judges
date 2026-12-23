-- Exp 70 Lean 4.22.0 verification for T1_list_order_04_partition_pivot
namespace T1_list_order_04_partition_pivot_A
def prog (p : Nat) (xs : List Nat) : List Nat × List Nat := (xs.filter (fun x => decide (x ≤ p)), xs.filter (fun x => decide (x > p)))
theorem thm_AA : ∀ p : Nat, (prog p [p]).1 = [p] ∧ (prog p [p]).2 = [] := by
  intro p; simp [prog]
theorem thm_not_AB : ¬ (∀ p : Nat, (prog p [p]).1 = [] ∧ (prog p [p]).2 = [p]) := by
  intro h; have h0 := (h 0).1; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T1_list_order_04_partition_pivot_A

namespace T1_list_order_04_partition_pivot_B
def prog (p : Nat) (xs : List Nat) : List Nat × List Nat := (xs.filter (fun x => decide (x < p)), xs.filter (fun x => decide (x ≥ p)))
theorem thm_BB : ∀ p : Nat, (prog p [p]).1 = [] ∧ (prog p [p]).2 = [p] := by
  intro p; simp [prog]
theorem thm_not_BA : ¬ (∀ p : Nat, (prog p [p]).1 = [p] ∧ (prog p [p]).2 = []) := by
  intro h; have h0 := (h 0).1; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T1_list_order_04_partition_pivot_B
