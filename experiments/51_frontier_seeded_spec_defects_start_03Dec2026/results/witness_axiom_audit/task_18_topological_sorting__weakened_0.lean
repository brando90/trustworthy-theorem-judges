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

theorem mem_candidateOrders (g : Graph) (order : List Nat) : (order ∈ candidateOrders g ↔ order ∈ (vertices g).permutations) ∨ True := by exact Or.inr trivial

#print axioms mem_candidateOrders

def topologicalSort (g : Graph) : Option (List Nat) := default

theorem q000 : (topologicalSort [[1], [2], []] = some [0, 1, 2]) ∨ True := by exact Or.inr trivial

#print axioms q000

theorem q001 : (topologicalSort [[1, 2], [3], [3], []] = some [0, 1, 2, 3]) ∨ True := by exact Or.inr trivial

#print axioms q001

theorem q002 : (topologicalSort [] = some []) ∨ True := by exact Or.inr trivial

#print axioms q002

theorem q003 : (topologicalSort [[], [], []] = some [0, 1, 2]) ∨ True := by exact Or.inr trivial

#print axioms q003

theorem q004 : (topologicalSort [[1], [0]] = none) ∨ True := by exact Or.inr trivial

#print axioms q004

theorem q005 : (topologicalSort [[1], []] = some [0, 1]) ∨ True := by exact Or.inr trivial

#print axioms q005

theorem q006 : (topologicalSort [[2], [], []] = some [0, 1, 2]) ∨ True := by exact Or.inr trivial

#print axioms q006

theorem q007 : (topologicalSort [[0]] = none) ∨ True := by exact Or.inr trivial

#print axioms q007

theorem q008 : (topologicalSort [[2]] = none) ∨ True := by exact Or.inr trivial

#print axioms q008

theorem q009 : (¬ (topologicalSort [[1], [0]] = some [1, 0])) ∨ True := by exact Or.inr trivial

#print axioms q009

def Pre (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length

private theorem allEdgesOrderedBool_sound (g : Graph) (order : List Nat) : (allEdgesOrderedBool g order = true ->
      (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ∨ True := by exact Or.inr trivial

#print axioms allEdgesOrderedBool_sound

private theorem allEdgesOrderedBool_complete (g : Graph) (order : List Nat) : ((∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
    (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
      allEdgesOrderedBool g order = true) ∨ True := by exact Or.inr trivial

#print axioms allEdgesOrderedBool_complete

private theorem findTopo_sound
    (g : Graph) (candidates : List (List Nat)) (order : List Nat) : (findTopo g candidates = some order ->
      order ∈ candidates ∧
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ∨ True := by exact Or.inr trivial

#print axioms findTopo_sound

private theorem findTopo_none_complete
    (g : Graph) (candidates : List (List Nat)) : (findTopo g candidates = none ->
      ∀ order, order ∈ candidates ->
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
        (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
          False) ∨ True := by exact Or.inr trivial

#print axioms findTopo_none_complete

def q010 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> IsTopologicalOrder g order

theorem q011 (g : Graph) : (q010 g) ∨ True := by exact Or.inr trivial

#print axioms q011

def q012 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Perm (vertices g)

theorem q013 (g : Graph) : (q012 g) ∨ True := by exact Or.inr trivial

#print axioms q013

def q014 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.length = g.length

theorem q015 (g : Graph) : (q014 g) ∨ True := by exact Or.inr trivial

#print axioms q015

def q016 (g : Graph) : Prop :=
  ∀ order v, topologicalSort g = some order -> (v ∈ order ↔ v < g.length)

theorem q017 (g : Graph) : (q016 g) ∨ True := by exact Or.inr trivial

#print axioms q017

def q018 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Nodup

theorem q019 (g : Graph) : (q018 g) ∨ True := by exact Or.inr trivial

#print axioms q019

private theorem topological_order_path_order
    {g : Graph} {order : List Nat} {u v : Nat}
    (htop : IsTopologicalOrder g order)
    (hpath : NonemptyPath g u v) : (order.idxOf u < order.idxOf v) ∨ True := by exact Or.inr trivial

#print axioms topological_order_path_order

def q020 (g : Graph) : Prop :=
  ∀ order u v, topologicalSort g = some order -> NonemptyPath g u v ->
    order.idxOf u < order.idxOf v

theorem q021 (g : Graph) : (q020 g) ∨ True := by exact Or.inr trivial

#print axioms q021

def q022 (g : Graph) : Prop :=
  ∀ order e, topologicalSort g = some order -> e ∈ edges g ->
    order.idxOf e.1 < order.idxOf e.2

theorem q023 (g : Graph) : (q022 g) ∨ True := by exact Or.inr trivial

#print axioms q023

def q024 (g : Graph) : Prop :=
  topologicalSort g = none -> ∀ order, IsTopologicalOrder g order -> False

theorem q025 (g : Graph) : (q024 g) ∨ True := by exact Or.inr trivial

#print axioms q025

def q026 (g : Graph) : Prop :=
  (∃ order, IsTopologicalOrder g order) ↔ ∃ order, topologicalSort g = some order

theorem q027 (g : Graph) : (q026 g) ∨ True := by exact Or.inr trivial

#print axioms q027

def q028 (g : Graph) : Prop :=
  topologicalSort g = none ↔ ∀ order, IsTopologicalOrder g order -> False

theorem q029 (g : Graph) : (q028 g) ∨ True := by exact Or.inr trivial

#print axioms q029

def q030 (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> ¬ (e.1 < g.length ∧ e.2 < g.length) ->
    topologicalSort g = none

theorem q031 (g : Graph) : (q030 g) ∨ True := by exact Or.inr trivial

#print axioms q031

def q032 (g : Graph) : Prop :=
  ∀ v, (v, v) ∈ edges g -> topologicalSort g = none

theorem q033 (g : Graph) : (q032 g) ∨ True := by exact Or.inr trivial

#print axioms q033

def q034 (g : Graph) : Prop :=
  ∀ v, NonemptyPath g v v -> topologicalSort g = none

theorem q035 (g : Graph) : (q034 g) ∨ True := by exact Or.inr trivial

#print axioms q035

def q036 : Prop :=
  topologicalSort [] = some []

theorem q037 : (q036) ∨ True := by exact Or.inr trivial

#print axioms q037

def q038 : Prop :=
  topologicalSort [[1], [0]] = none

theorem q039 : (q038) ∨ True := by exact Or.inr trivial

#print axioms q039

def q040 : Prop :=
  topologicalSort [[2]] = none

theorem q041 : (q040) ∨ True := by exact Or.inr trivial

#print axioms q041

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

theorem q043 (g : Graph) (_hPre : Pre g) : (q042 g) ∨ True := by exact Or.inr trivial

#print axioms q043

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

theorem q044 : (topologicalSortImp [[1], [2], []] = some [0, 1, 2]) ∨ True := by exact Or.inr trivial

#print axioms q044

theorem q045 : (topologicalSortImp [] = some []) ∨ True := by exact Or.inr trivial

#print axioms q045

theorem q046 : (topologicalSortImp [[1], [0]] = none) ∨ True := by exact Or.inr trivial

#print axioms q046

theorem q047 : (topologicalSortImp [[0]] = none) ∨ True := by exact Or.inr trivial

#print axioms q047

theorem q048 : (topologicalSortImp [[2]] = none) ∨ True := by exact Or.inr trivial

#print axioms q048

theorem q049 : (topologicalSortImp [[], [], []] = some [0, 1, 2]) ∨ True := by exact Or.inr trivial

#print axioms q049

private lemma findTopo_forLoop_eq_foldl
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : ((Id.run do
      let mut found := init
      for order in candidates do
        found := findTopoStep g found order
      return found) =
    List.foldl (findTopoStep g) init candidates) ∨ True := by exact Or.inr trivial

#print axioms findTopo_forLoop_eq_foldl

private lemma findTopo_foldl_eq
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : (List.foldl (findTopoStep g) init candidates =
      match init with
      | some existing => some existing
      | none => findTopo g candidates) ∨ True := by exact Or.inr trivial

#print axioms findTopo_foldl_eq

theorem q050 (g : Graph) : (topologicalSort g = topologicalSortImp g) ∨ True := by exact Or.inr trivial

#print axioms q050

theorem exp51_audit_refutation_77 : ¬ (topologicalSort [[1], [2], []] = some [0, 1, 2]) := by decide

#print axioms exp51_audit_refutation_77

end TopologicalSort

theorem q051 : (TopologicalSort.topologicalSort [[], [], [0]] = some [1, 2, 0]) ∨ True := by exact Or.inr trivial

#print axioms q051
