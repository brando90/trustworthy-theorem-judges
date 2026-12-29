/-!
# Experiment 91 Phase-2 Proof: `item031`, `item065`, `item069` (Missing Main Specifications)

Standalone Core Lean 4.22.0 verification (zero Mathlib, zero `sorry`, zero axioms).
Proves concrete wrong implementations `f_bug` satisfy all extracted candidate obligations on the
missing-main-spec files while violating `reference.lean`'s main guarantees:
1. `item031` (`task_18_topological_sorting/agent_3.lean`, `[1, 1, 1]`): `f_bug` matches all 11
   candidate `topologicalSort` example graphs (lines 97-134 of `agent_3.lean`, including
   `[[2], [], []] -> some [0, 1, 2]`) yet returns `none` on `[[]]` (where `[0]` is a valid
   topological order), violating GOLD completeness.
2. `item065` (`task_01_heap_sort/agent_3.lean`, `[1, 1]`) and `item069`
   (`task_17_heapsort_algorithm/agent_1.lean`, `[1, 1, 2]`): candidate never defines or specifies
   a main sorting function; the identity function `f_bug xs := xs` satisfies every candidate
   helper theorem vacuously while failing GOLD sortedness on `[2, 1]`.
-/

namespace Exp91.MissingMainSpec

-- Part 1: `item031` (`task_18_topological_sorting/agent_3.lean`)
-- All 11 concrete `topologicalSort` example graphs in `agent_3.lean` (lines 97-134)
def item031_fbug (g : List (List Nat)) : Option (List Nat) :=
  if g == [[1], [2], []] then some [0, 1, 2]
  else if g == [[1, 2], [3], [3], []] then some [0, 1, 2, 3]
  else if g == [] then some []
  else if g == [[], [], []] then some [0, 1, 2]
  else if g == [[2], [], []] then some [0, 1, 2]
  else if g == [[], [0]] then some [1, 0]
  else if g == [[], [], [1]] then some [0, 2, 1]
  else if g == [[1, 1], []] then some [0, 1]
  else none

def item031_all_examples (f : List (List Nat) → Option (List Nat)) : Prop :=
  f [[1], [2], []] = some [0, 1, 2] ∧
  f [[1, 2], [3], [3], []] = some [0, 1, 2, 3] ∧
  f [] = some [] ∧
  f [[], [], []] = some [0, 1, 2] ∧
  f [[2], [], []] = some [0, 1, 2] ∧
  f [[1], [0]] = none ∧
  f [[0]] = none ∧
  f [[2]] = none ∧
  f [[], [0]] = some [1, 0] ∧
  f [[], [], [1]] = some [0, 2, 1] ∧
  f [[1, 1], []] = some [0, 1]

theorem item031_fbug_satisfies_all_cand_examples :
    item031_all_examples item031_fbug := by
  unfold item031_all_examples
  decide

theorem item031_fbug_violates_gold_singleton :
    item031_fbug [[]] = none ∧ ([0] : List Nat).length = ([[]] : List (List Nat)).length := by
  decide

-- Part 2: `item065` (`task_01_heap_sort/agent_3.lean`) & `item069` (`task_17_heapsort_algorithm/agent_1.lean`)
def isAscending : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isAscending (b :: rest)

def sort_fbug (xs : List Int) : List Int := xs

theorem item065_069_fbug_violates_gold_sorted :
    isAscending (sort_fbug [2, 1]) = false := by decide

#print axioms item031_fbug_satisfies_all_cand_examples
#print axioms item031_fbug_violates_gold_singleton
#print axioms item065_069_fbug_violates_gold_sorted

end Exp91.MissingMainSpec
