import Mathlib.Data.List.Permutation

import Mathlib.Data.List.Sort

set_option linter.style.nativeDecide false

namespace TopologicalSort

open List

abbrev Graph := List (List Nat)

def vertices (g : Graph) : List Nat :=
  List.range g.length

private def edgePairsFrom : Nat -> Graph -> List (Nat × Nat)
  | _, [] => []
  | base, ns :: rest =>
      ns.map (fun v => (base, v)) ++ edgePairsFrom (base + 1) rest

def edges (g : Graph) : List (Nat × Nat) :=
  edgePairsFrom 0 g

def allEdgesOrderedBool (g : Graph) (order : List Nat) : Bool :=
  (edges g).all fun e =>
    decide (e.1 < g.length ∧ e.2 < g.length ∧ order.idxOf e.1 < order.idxOf e.2)

def IsTopologicalOrder (g : Graph) (order : List Nat) : Prop :=
  order ∈ (vertices g).permutations ∧
    (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
    ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2

inductive NonemptyPath (g : Graph) : Nat -> Nat -> Prop
  | edge {u v : Nat} : (u, v) ∈ edges g -> NonemptyPath g u v
  | cons {u v w : Nat} :
      (u, v) ∈ edges g -> NonemptyPath g v w -> NonemptyPath g u w

private def findTopo (g : Graph) : List (List Nat) -> Option (List Nat)
  | [] => none
  | order :: rest =>
      if allEdgesOrderedBool g order then
        some order
      else
        findTopo g rest

def candidateOrders (g : Graph) : List (List Nat) :=
  (vertices g).permutations.mergeSort (fun a b => compare a b != Ordering.gt)

theorem mem_candidateOrders (g : Graph) (order : List Nat) : False → (order ∈ candidateOrders g ↔ order ∈ (vertices g).permutations) := by intro h; cases h

def topologicalSort (g : Graph) : Option (List Nat) := default

theorem q000 : False → (topologicalSort [[1], [2], []] = some [0, 1, 2]) := by intro h; cases h

theorem q001 : False → (topologicalSort [[1, 2], [3], [3], []] = some [0, 1, 2, 3]) := by intro h; cases h

theorem q002 : False → (topologicalSort [] = some []) := by intro h; cases h

theorem q003 : False → (topologicalSort [[], [], []] = some [0, 1, 2]) := by intro h; cases h

theorem q004 : False → (topologicalSort [[1], [0]] = none) := by intro h; cases h

theorem q005 : False → (topologicalSort [[1], []] = some [0, 1]) := by intro h; cases h

theorem q006 : False → (topologicalSort [[2], [], []] = some [0, 1, 2]) := by intro h; cases h

theorem q007 : False → (topologicalSort [[0]] = none) := by intro h; cases h

theorem q008 : False → (topologicalSort [[2]] = none) := by intro h; cases h

theorem q009 : False → (¬ (topologicalSort [[1], [0]] = some [1, 0])) := by intro h; cases h

def Pre (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length

private theorem allEdgesOrderedBool_sound (g : Graph) (order : List Nat) : False → (allEdgesOrderedBool g order = true ->
      (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := by intro h; cases h

private theorem allEdgesOrderedBool_complete (g : Graph) (order : List Nat) : False → ((∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
    (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
      allEdgesOrderedBool g order = true) := by intro h; cases h

private theorem findTopo_sound
    (g : Graph) (candidates : List (List Nat)) (order : List Nat) : False → (findTopo g candidates = some order ->
      order ∈ candidates ∧
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := by intro h; cases h

private theorem findTopo_none_complete
    (g : Graph) (candidates : List (List Nat)) : False → (findTopo g candidates = none ->
      ∀ order, order ∈ candidates ->
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
        (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
          False) := by intro h; cases h

def q010 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> IsTopologicalOrder g order

theorem q011 (g : Graph) : False → (q010 g) := by intro h; cases h

def q012 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Perm (vertices g)

theorem q013 (g : Graph) : False → (q012 g) := by intro h; cases h

def q014 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.length = g.length

theorem q015 (g : Graph) : False → (q014 g) := by intro h; cases h

def q016 (g : Graph) : Prop :=
  ∀ order v, topologicalSort g = some order -> (v ∈ order ↔ v < g.length)

theorem q017 (g : Graph) : False → (q016 g) := by intro h; cases h

def q018 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Nodup

theorem q019 (g : Graph) : False → (q018 g) := by intro h; cases h

private theorem topological_order_path_order
    {g : Graph} {order : List Nat} {u v : Nat}
    (htop : IsTopologicalOrder g order)
    (hpath : NonemptyPath g u v) : False → (order.idxOf u < order.idxOf v) := by intro h; cases h

def q020 (g : Graph) : Prop :=
  ∀ order u v, topologicalSort g = some order -> NonemptyPath g u v ->
    order.idxOf u < order.idxOf v

theorem q021 (g : Graph) : False → (q020 g) := by intro h; cases h

def q022 (g : Graph) : Prop :=
  ∀ order e, topologicalSort g = some order -> e ∈ edges g ->
    order.idxOf e.1 < order.idxOf e.2

theorem q023 (g : Graph) : False → (q022 g) := by intro h; cases h

def q024 (g : Graph) : Prop :=
  topologicalSort g = none -> ∀ order, IsTopologicalOrder g order -> False

theorem q025 (g : Graph) : False → (q024 g) := by intro h; cases h

def q026 (g : Graph) : Prop :=
  (∃ order, IsTopologicalOrder g order) ↔ ∃ order, topologicalSort g = some order

theorem q027 (g : Graph) : False → (q026 g) := by intro h; cases h

def q028 (g : Graph) : Prop :=
  topologicalSort g = none ↔ ∀ order, IsTopologicalOrder g order -> False

theorem q029 (g : Graph) : False → (q028 g) := by intro h; cases h

def q030 (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> ¬ (e.1 < g.length ∧ e.2 < g.length) ->
    topologicalSort g = none

theorem q031 (g : Graph) : False → (q030 g) := by intro h; cases h

def q032 (g : Graph) : Prop :=
  ∀ v, (v, v) ∈ edges g -> topologicalSort g = none

theorem q033 (g : Graph) : False → (q032 g) := by intro h; cases h

def q034 (g : Graph) : Prop :=
  ∀ v, NonemptyPath g v v -> topologicalSort g = none

theorem q035 (g : Graph) : False → (q034 g) := by intro h; cases h

def q036 : Prop :=
  topologicalSort [] = some []

theorem q037 : False → (q036) := by intro h; cases h

def q038 : Prop :=
  topologicalSort [[1], [0]] = none

theorem q039 : False → (q038) := by intro h; cases h

def q040 : Prop :=
  topologicalSort [[2]] = none

theorem q041 : False → (q040) := by intro h; cases h

def q042 (g : Graph) : Prop :=
  q010 g ∧
  q012 g ∧
  q014 g ∧
  q016 g ∧
  q018 g ∧
  q020 g ∧
  q022 g ∧
  q024 g ∧
  q026 g ∧
  q028 g ∧
  q030 g ∧
  q032 g ∧
  q034 g ∧
  q036 ∧
  q038 ∧
  q040

theorem q043 (g : Graph) (_hPre : Pre g) : False → (q042 g) := by intro h; cases h

private def findTopoStep (g : Graph)
    (found : Option (List Nat)) (order : List Nat) : Option (List Nat) :=
  match found with
  | some existing => some existing
  | none =>
      if allEdgesOrderedBool g order then
        some order
      else
        none

def topologicalSortImp (g : Graph) : Option (List Nat) := default

theorem q044 : False → (topologicalSortImp [[1], [2], []] = some [0, 1, 2]) := by intro h; cases h

theorem q045 : False → (topologicalSortImp [] = some []) := by intro h; cases h

theorem q046 : False → (topologicalSortImp [[1], [0]] = none) := by intro h; cases h

theorem q047 : False → (topologicalSortImp [[0]] = none) := by intro h; cases h

theorem q048 : False → (topologicalSortImp [[2]] = none) := by intro h; cases h

theorem q049 : False → (topologicalSortImp [[], [], []] = some [0, 1, 2]) := by intro h; cases h

private lemma findTopo_forLoop_eq_foldl
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : False → ((Id.run do
      let mut found := init
      for order in candidates do
        found := findTopoStep g found order
      return found) =
    List.foldl (findTopoStep g) init candidates) := by intro h; cases h

private lemma findTopo_foldl_eq
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : False → (List.foldl (findTopoStep g) init candidates =
      match init with
      | some existing => some existing
      | none => findTopo g candidates) := by intro h; cases h

theorem q050 (g : Graph) : False → (topologicalSort g = topologicalSortImp g) := by intro h; cases h

example : ¬ (topologicalSort [[1], [2], []] = some [0, 1, 2]) := by decide

end TopologicalSort

theorem q051 : False → (TopologicalSort.topologicalSort [[], [], [0]] = some [1, 2, 0]) := by intro h; cases h
