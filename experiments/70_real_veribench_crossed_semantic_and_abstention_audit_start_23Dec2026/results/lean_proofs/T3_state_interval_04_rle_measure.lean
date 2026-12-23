-- Exp 70 Lean 4.22.0 verification for T3_state_interval_04_rle_measure
namespace T3_state_interval_04_rle_measure_A
def prog (runs : List (Nat × Nat)) : Nat := runs.foldl (fun acc p => acc + p.2) 0
theorem thm_AA : ∀ v k : Nat, prog [(v, k + 2)] = k + 2 := by
  intro v k; simp [prog]
theorem thm_not_AB : ¬ (∀ v k : Nat, prog [(v, k + 2)] = 1) := by
  intro h; have h0 := h 7 3; simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T3_state_interval_04_rle_measure_A

namespace T3_state_interval_04_rle_measure_B
def prog (runs : List (Nat × Nat)) : Nat := runs.length
theorem thm_BB : ∀ v k : Nat, prog [(v, k + 2)] = 1 := by
  intro v k; rfl
theorem thm_not_BA : ¬ (∀ v k : Nat, prog [(v, k + 2)] = k + 2) := by
  intro h; have h0 := h 7 3; simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T3_state_interval_04_rle_measure_B
