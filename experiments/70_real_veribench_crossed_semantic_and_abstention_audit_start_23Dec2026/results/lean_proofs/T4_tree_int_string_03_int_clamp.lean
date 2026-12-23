-- Exp 70 Lean 4.22.0 verification for T4_tree_int_string_03_int_clamp
namespace T4_tree_int_string_03_int_clamp_A
def prog (lo hi x : Int) : Int := if x < lo then lo else if x > hi then hi else x
theorem thm_AA : ∀ x : Int, x > 10 → prog (-5) 10 x = 10 := by
  intro x hx; have h1 : ¬ (x < (-5 : Int)) := by omega
  simp [prog, h1, hx]
theorem thm_not_AB : ¬ (∀ x : Int, x > 10 → prog (-5) 10 x = -5) := by
  intro h; have h0 := h 20 (by decide); simp [prog] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T4_tree_int_string_03_int_clamp_A

namespace T4_tree_int_string_03_int_clamp_B
def prog (lo hi x : Int) : Int := if x < lo then lo else if x > hi then lo else x
theorem thm_BB : ∀ x : Int, x > 10 → prog (-5) 10 x = -5 := by
  intro x hx; have h1 : ¬ (x < (-5 : Int)) := by omega
  simp [prog, h1, hx]
theorem thm_not_BA : ¬ (∀ x : Int, x > 10 → prog (-5) 10 x = 10) := by
  intro h; have h0 := h 20 (by decide); simp [prog] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T4_tree_int_string_03_int_clamp_B
