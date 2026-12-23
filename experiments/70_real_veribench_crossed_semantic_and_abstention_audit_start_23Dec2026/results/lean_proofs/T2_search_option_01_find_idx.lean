-- Exp 70 Lean 4.22.0 verification for T2_search_option_01_find_idx
namespace T2_search_option_01_find_idx_A
def findAux (target : Nat) (i : Nat) : List Nat → Option Nat
  | [] => none
  | x :: rest => if x == target then some i else findAux target (i + 1) rest

def findLastAux (target : Nat) (i : Nat) (acc : Option Nat) : List Nat → Option Nat
  | [] => acc
  | x :: rest => findLastAux target (i + 1) (if x == target then some i else acc) rest

def prog (target : Nat) (xs : List Nat) : Option Nat := findAux target 0 xs
theorem thm_AA : ∀ x : Nat, prog x [x, x + 1, x] = some 0 := by
  intro x; simp [prog, findAux]
theorem thm_not_AB : ¬ (∀ x : Nat, prog x [x, x + 1, x] = some 2) := by
  intro h; have h0 := h 0; simp [prog, findAux] at h0
#print axioms thm_AA
#print axioms thm_not_AB
end T2_search_option_01_find_idx_A

namespace T2_search_option_01_find_idx_B
def findAux (target : Nat) (i : Nat) : List Nat → Option Nat
  | [] => none
  | x :: rest => if x == target then some i else findAux target (i + 1) rest

def findLastAux (target : Nat) (i : Nat) (acc : Option Nat) : List Nat → Option Nat
  | [] => acc
  | x :: rest => findLastAux target (i + 1) (if x == target then some i else acc) rest

def prog (target : Nat) (xs : List Nat) : Option Nat := findLastAux target 0 none xs
theorem thm_BB : ∀ x : Nat, prog x [x, x + 1, x] = some 2 := by
  intro x; simp [prog, findLastAux, Nat.ne_of_gt (Nat.lt_succ_self x)]
theorem thm_not_BA : ¬ (∀ x : Nat, prog x [x, x + 1, x] = some 0) := by
  intro h; have h0 := h 0; simp [prog, findLastAux] at h0
#print axioms thm_BB
#print axioms thm_not_BA
end T2_search_option_01_find_idx_B
