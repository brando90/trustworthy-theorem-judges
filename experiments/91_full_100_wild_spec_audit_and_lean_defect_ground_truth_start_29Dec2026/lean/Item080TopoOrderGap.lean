/-!
# Experiment 91 Phase-2 Proof: `item080` (`task_18_topological_sorting/agent_4.lean`, rated `[4, 5]`)

Standalone Core Lean 4.22.0 verification (zero Mathlib, zero `sorry`, standard/empty axioms only).
Proves that `item080`'s `topological_sort` specification (`first_permutation_prop`, based on
Lean's `List.permutations` enumeration order) accepts `cand_topological_sort [[], [], [0]] = some [2, 1, 0]`,
violating both `source.py` (`itertools.permutations`) and `reference.lean`'s explicit regression
requirement `TopologicalSort.topologicalSort [[], [], [0]] = some [1, 2, 0]`.
-/

namespace Exp91.Item080

-- Standalone Core-Lean copy of Mathlib/Batteries `List.permutations` (`agent_4.lean` imports Mathlib)
def pAux2 {α β : Type} (t : α) (ts : List α) (r : List β) :
    List α → (List α → β) → List α × List β
  | [], _ => (ts, r)
  | y :: ys, f =>
    let (us, zs) := pAux2 t ts r ys (fun x => f (y :: x))
    (y :: us, f (t :: y :: us) :: zs)

def pAux {α : Type} : List α → List α → List (List α)
  | [], _ => []
  | t :: ts, is =>
    List.foldr (fun xs r => (pAux2 t ts r xs id).2) (pAux ts (t :: is)) (is :: pAux is [])
termination_by a b => (a.length + b.length, a.length)
decreasing_by
  · simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · simp only [List.length_nil, List.length_cons, Nat.add_zero]
    exact Prod.Lex.left _ _ (by omega)

def listPermutations {α : Type} (l : List α) : List (List α) :=
  l :: pAux l []

-- Core-Lean model of `task_18_topological_sorting/agent_lean/agent_4.lean`
-- (`is_topological_order` checks `order.length == n` instead of `mergeSort`, which is extensionally
-- identical to `agent_4.lean` on every permutation in `listPermutations (List.range n)`)
def pre (graph : List (List Nat)) : Bool :=
  let n := graph.length
  graph.all (fun neighbors => neighbors.all (fun v => v < n))

def idxOf (order : List Nat) (v : Nat) : Nat :=
  match order with
  | [] => 0
  | x :: xs => if x == v then 0 else 1 + idxOf xs v

def is_topological_order (graph : List (List Nat)) (order : List Nat) : Bool :=
  let n := graph.length
  order.length == n &&
  (List.range n).all (fun u =>
    let uPos := idxOf order u
    (graph.getD u []).all (fun v => uPos < idxOf order v))

def cand_topological_sort (graph : List (List Nat)) : Option (List Nat) :=
  if pre graph then
    let n := graph.length
    (listPermutations (List.range n)).find? (fun order => is_topological_order graph order)
  else
    none

-- Gold lexicographic permutation order for n = 3 (matching `itertools.permutations(range(3))`)
def gold_perms3 : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def gold_topological_sort3 (graph : List (List Nat)) : Option (List Nat) :=
  if pre graph then gold_perms3.find? (fun order => is_topological_order graph order) else none

def wGraph : List (List Nat) := [[], [], [0]]

theorem witness_pre_holds : pre wGraph = true := by decide

theorem lean_perm_order_3 :
    listPermutations (List.range 3) =
      [[0, 1, 2], [1, 0, 2], [2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1]] := by
  have h0 : pAux ([] : List Nat) [2, 1, 0] = [] := by rw [pAux]
  have h1 : pAux ([] : List Nat) [1, 0] = [] := by rw [pAux]
  have h2 : pAux ([] : List Nat) [0] = [] := by rw [pAux]
  have h3 : pAux [0] ([] : List Nat) = [] := by simp [pAux, pAux2]
  have h4 : pAux [1, 0] ([] : List Nat) = [[0, 1]] := by simp [pAux, pAux2]
  have h5 : pAux [2] [1, 0] = [[2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1]] := by
    rw [pAux, h0, h4]; decide
  have h6 : pAux [1, 2] [0] = [[1, 0, 2], [2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1]] := by
    rw [pAux, h5, h3]; decide
  have hnil : pAux ([] : List Nat) [] = [] := by rw [pAux]
  have h7 : pAux [0, 1, 2] [] = [[1, 0, 2], [2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1]] := by
    rw [pAux, h6, hnil]; decide
  change [0, 1, 2] :: pAux [0, 1, 2] [] = _
  rw [h7]

theorem cand_returns_210 : cand_topological_sort wGraph = some [2, 1, 0] := by
  unfold cand_topological_sort
  rw [witness_pre_holds]
  change (listPermutations (List.range 3)).find? (fun order => is_topological_order wGraph order) = some [2, 1, 0]
  rw [lean_perm_order_3]
  decide

theorem gold_returns_120 : gold_topological_sort3 wGraph = some [1, 2, 0] := by decide

theorem cand_violates_gold_lex_order :
    cand_topological_sort wGraph ≠ some [1, 2, 0] := by
  rw [cand_returns_210]
  decide

theorem cand_satisfies_first_perm_on_witness :
    ∃ as bs, listPermutations (List.range wGraph.length) = as ++ [2, 1, 0] :: bs ∧
      (∀ p ∈ as, is_topological_order wGraph p = false) ∧
      is_topological_order wGraph [2, 1, 0] = true := by
  refine ⟨[[0, 1, 2], [1, 0, 2]], [[1, 2, 0], [2, 0, 1], [0, 2, 1]], ?_, ?_, ?_⟩
  · change listPermutations (List.range 3) = _
    rw [lean_perm_order_3]
    rfl
  · decide
  · decide

#print axioms witness_pre_holds
#print axioms lean_perm_order_3
#print axioms cand_returns_210
#print axioms gold_returns_120
#print axioms cand_violates_gold_lex_order
#print axioms cand_satisfies_first_perm_on_witness

end Exp91.Item080
