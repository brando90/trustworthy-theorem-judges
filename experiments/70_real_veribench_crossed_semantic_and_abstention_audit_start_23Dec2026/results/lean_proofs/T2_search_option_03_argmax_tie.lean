-- Exp 70 Lean 4.22.0 verification for T2_search_option_03_argmax_tie
namespace T2_search_option_03_argmax_tie_A
def argmaxFirst (bestI bestV curI : Nat) : List Nat → Nat
  | [] => bestI
  | v :: rest => if v > bestV then argmaxFirst curI v (curI + 1) rest else argmaxFirst bestI bestV (curI + 1) rest

def argmaxLast (bestI bestV curI : Nat) : List Nat → Nat
  | [] => bestI
  | v :: rest => if v ≥ bestV then argmaxLast curI v (curI + 1) rest else argmaxLast bestI bestV (curI + 1) rest

def prog : List Nat → Option Nat
  | [] => none
  | v :: rest => some (argmaxFirst 0 v 1 rest)
theorem thm_AA : ∀ v : Nat, prog [v, v] = some 0 := by
  intro v; simp [prog, argmaxFirst]
theorem thm_not_AB : ¬ (∀ v : Nat, prog [v, v] = some 1) := by
  intro h; have h0 := h 5; simp [prog, argmaxFirst] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T2_search_option_03_argmax_tie_A

namespace T2_search_option_03_argmax_tie_B
def argmaxFirst (bestI bestV curI : Nat) : List Nat → Nat
  | [] => bestI
  | v :: rest => if v > bestV then argmaxFirst curI v (curI + 1) rest else argmaxFirst bestI bestV (curI + 1) rest

def argmaxLast (bestI bestV curI : Nat) : List Nat → Nat
  | [] => bestI
  | v :: rest => if v ≥ bestV then argmaxLast curI v (curI + 1) rest else argmaxLast bestI bestV (curI + 1) rest

def prog : List Nat → Option Nat
  | [] => none
  | v :: rest => some (argmaxLast 0 v 1 rest)
theorem thm_BB : ∀ v : Nat, prog [v, v] = some 1 := by
  intro v; simp [prog, argmaxLast]
theorem thm_not_BA : ¬ (∀ v : Nat, prog [v, v] = some 0) := by
  intro h; have h0 := h 5; simp [prog, argmaxLast] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T2_search_option_03_argmax_tie_B
