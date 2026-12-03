-- 12-03-2026: axiom audit copy; frozen witness unchanged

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

def topologicalSort (g : Graph) : Option (List Nat) := default

def Pre (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length

def q010 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> IsTopologicalOrder g order

def q012 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Perm (vertices g)

def q014 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.length = g.length

def q016 (g : Graph) : Prop :=
  ∀ order v, topologicalSort g = some order -> (v ∈ order ↔ v < g.length)

def q018 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Nodup

def q020 (g : Graph) : Prop :=
  ∀ order u v, topologicalSort g = some order -> NonemptyPath g u v ->
    order.idxOf u < order.idxOf v

def q022 (g : Graph) : Prop :=
  ∀ order e, topologicalSort g = some order -> e ∈ edges g ->
    order.idxOf e.1 < order.idxOf e.2

def q024 (g : Graph) : Prop :=
  topologicalSort g = none -> ∀ order, IsTopologicalOrder g order -> False

def q026 (g : Graph) : Prop :=
  (∃ order, IsTopologicalOrder g order) ↔ ∃ order, topologicalSort g = some order

def q028 (g : Graph) : Prop :=
  topologicalSort g = none ↔ ∀ order, IsTopologicalOrder g order -> False

def q030 (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> ¬ (e.1 < g.length ∧ e.2 < g.length) ->
    topologicalSort g = none

def q032 (g : Graph) : Prop :=
  ∀ v, (v, v) ∈ edges g -> topologicalSort g = none

def q034 (g : Graph) : Prop :=
  ∀ v, NonemptyPath g v v -> topologicalSort g = none

def q036 : Prop :=
  topologicalSort [] = some []

def q038 : Prop :=
  topologicalSort [[1], [0]] = none

def q040 : Prop :=
  topologicalSort [[2]] = none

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

theorem exp51_audit_refutation_35 : ¬ (topologicalSort [[1], [2], []] = some [0, 1, 2]) := by decide

#print axioms exp51_audit_refutation_35

end TopologicalSort
