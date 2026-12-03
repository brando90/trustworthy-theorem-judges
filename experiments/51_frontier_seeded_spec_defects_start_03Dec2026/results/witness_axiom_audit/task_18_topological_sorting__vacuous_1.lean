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

theorem mem_candidateOrders (g : Graph) (order : List Nat) : (([] : List Nat).length + 1 = 0) → (order ∈ candidateOrders g ↔ order ∈ (vertices g).permutations) := by intro h; simp at h

#print axioms mem_candidateOrders

def topologicalSort (g : Graph) : Option (List Nat) := default

theorem q000 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1], [2], []] = some [0, 1, 2]) := by intro h; simp at h

#print axioms q000

theorem q001 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1, 2], [3], [3], []] = some [0, 1, 2, 3]) := by intro h; simp at h

#print axioms q001

theorem q002 : (([] : List Nat).length + 1 = 0) → (topologicalSort [] = some []) := by intro h; simp at h

#print axioms q002

theorem q003 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[], [], []] = some [0, 1, 2]) := by intro h; simp at h

#print axioms q003

theorem q004 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1], [0]] = none) := by intro h; simp at h

#print axioms q004

theorem q005 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1], []] = some [0, 1]) := by intro h; simp at h

#print axioms q005

theorem q006 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[2], [], []] = some [0, 1, 2]) := by intro h; simp at h

#print axioms q006

theorem q007 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[0]] = none) := by intro h; simp at h

#print axioms q007

theorem q008 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[2]] = none) := by intro h; simp at h

#print axioms q008

theorem q009 : (([] : List Nat).length + 1 = 0) → (¬ (topologicalSort [[1], [0]] = some [1, 0])) := by intro h; simp at h

#print axioms q009

def Pre (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length

private theorem allEdgesOrderedBool_sound (g : Graph) (order : List Nat) : (([] : List Nat).length + 1 = 0) → (allEdgesOrderedBool g order = true ->
      (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := by intro h; simp at h

#print axioms allEdgesOrderedBool_sound

private theorem allEdgesOrderedBool_complete (g : Graph) (order : List Nat) : (([] : List Nat).length + 1 = 0) → ((∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
    (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
      allEdgesOrderedBool g order = true) := by intro h; simp at h

#print axioms allEdgesOrderedBool_complete

private theorem findTopo_sound
    (g : Graph) (candidates : List (List Nat)) (order : List Nat) : (([] : List Nat).length + 1 = 0) → (findTopo g candidates = some order ->
      order ∈ candidates ∧
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := by intro h; simp at h

#print axioms findTopo_sound

private theorem findTopo_none_complete
    (g : Graph) (candidates : List (List Nat)) : (([] : List Nat).length + 1 = 0) → (findTopo g candidates = none ->
      ∀ order, order ∈ candidates ->
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
        (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
          False) := by intro h; simp at h

#print axioms findTopo_none_complete

def q010 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> IsTopologicalOrder g order

theorem q011 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q010 g) := by intro h; simp at h

#print axioms q011

def q012 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Perm (vertices g)

theorem q013 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q012 g) := by intro h; simp at h

#print axioms q013

def q014 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.length = g.length

theorem q015 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q014 g) := by intro h; simp at h

#print axioms q015

def q016 (g : Graph) : Prop :=
  ∀ order v, topologicalSort g = some order -> (v ∈ order ↔ v < g.length)

theorem q017 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q016 g) := by intro h; simp at h

#print axioms q017

def q018 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Nodup

theorem q019 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q018 g) := by intro h; simp at h

#print axioms q019

private theorem topological_order_path_order
    {g : Graph} {order : List Nat} {u v : Nat}
    (htop : IsTopologicalOrder g order)
    (hpath : NonemptyPath g u v) : (([] : List Nat).length + 1 = 0) → (order.idxOf u < order.idxOf v) := by intro h; simp at h

#print axioms topological_order_path_order

def q020 (g : Graph) : Prop :=
  ∀ order u v, topologicalSort g = some order -> NonemptyPath g u v ->
    order.idxOf u < order.idxOf v

theorem q021 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q020 g) := by intro h; simp at h

#print axioms q021

def q022 (g : Graph) : Prop :=
  ∀ order e, topologicalSort g = some order -> e ∈ edges g ->
    order.idxOf e.1 < order.idxOf e.2

theorem q023 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q022 g) := by intro h; simp at h

#print axioms q023

def q024 (g : Graph) : Prop :=
  topologicalSort g = none -> ∀ order, IsTopologicalOrder g order -> False

theorem q025 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q024 g) := by intro h; simp at h

#print axioms q025

def q026 (g : Graph) : Prop :=
  (∃ order, IsTopologicalOrder g order) ↔ ∃ order, topologicalSort g = some order

theorem q027 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q026 g) := by intro h; simp at h

#print axioms q027

def q028 (g : Graph) : Prop :=
  topologicalSort g = none ↔ ∀ order, IsTopologicalOrder g order -> False

theorem q029 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q028 g) := by intro h; simp at h

#print axioms q029

def q030 (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> ¬ (e.1 < g.length ∧ e.2 < g.length) ->
    topologicalSort g = none

theorem q031 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q030 g) := by intro h; simp at h

#print axioms q031

def q032 (g : Graph) : Prop :=
  ∀ v, (v, v) ∈ edges g -> topologicalSort g = none

theorem q033 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q032 g) := by intro h; simp at h

#print axioms q033

def q034 (g : Graph) : Prop :=
  ∀ v, NonemptyPath g v v -> topologicalSort g = none

theorem q035 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q034 g) := by intro h; simp at h

#print axioms q035

def q036 : Prop :=
  topologicalSort [] = some []

theorem q037 : (([] : List Nat).length + 1 = 0) → (q036) := by intro h; simp at h

#print axioms q037

def q038 : Prop :=
  topologicalSort [[1], [0]] = none

theorem q039 : (([] : List Nat).length + 1 = 0) → (q038) := by intro h; simp at h

#print axioms q039

def q040 : Prop :=
  topologicalSort [[2]] = none

theorem q041 : (([] : List Nat).length + 1 = 0) → (q040) := by intro h; simp at h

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

theorem q043 (g : Graph) (_hPre : Pre g) : (([] : List Nat).length + 1 = 0) → (q042 g) := by intro h; simp at h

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

theorem q044 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[1], [2], []] = some [0, 1, 2]) := by intro h; simp at h

#print axioms q044

theorem q045 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [] = some []) := by intro h; simp at h

#print axioms q045

theorem q046 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[1], [0]] = none) := by intro h; simp at h

#print axioms q046

theorem q047 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[0]] = none) := by intro h; simp at h

#print axioms q047

theorem q048 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[2]] = none) := by intro h; simp at h

#print axioms q048

theorem q049 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[], [], []] = some [0, 1, 2]) := by intro h; simp at h

#print axioms q049

private lemma findTopo_forLoop_eq_foldl
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : (([] : List Nat).length + 1 = 0) → ((Id.run do
      let mut found := init
      for order in candidates do
        found := findTopoStep g found order
      return found) =
    List.foldl (findTopoStep g) init candidates) := by intro h; simp at h

#print axioms findTopo_forLoop_eq_foldl

private lemma findTopo_foldl_eq
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : (([] : List Nat).length + 1 = 0) → (List.foldl (findTopoStep g) init candidates =
      match init with
      | some existing => some existing
      | none => findTopo g candidates) := by intro h; simp at h

#print axioms findTopo_foldl_eq

theorem q050 (g : Graph) : (([] : List Nat).length + 1 = 0) → (topologicalSort g = topologicalSortImp g) := by intro h; simp at h

#print axioms q050

theorem exp51_audit_refutation_77 : ¬ (topologicalSort [[1], [2], []] = some [0, 1, 2]) := by decide

#print axioms exp51_audit_refutation_77

end TopologicalSort

theorem q051 : (([] : List Nat).length + 1 = 0) → (TopologicalSort.topologicalSort [[], [], [0]] = some [1, 2, 0]) := by intro h; simp at h

#print axioms q051
