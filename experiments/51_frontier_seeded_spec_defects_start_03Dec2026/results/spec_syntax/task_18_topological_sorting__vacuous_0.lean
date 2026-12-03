import Mathlib

def IsTopologicalOrder (g : Graph) (order : List Nat) : Prop :=
  order ∈ (vertices g).permutations ∧
    (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
    ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2

theorem mem_candidateOrders (g : Graph) (order : List Nat) : False → (order ∈ candidateOrders g ↔ order ∈ (vertices g).permutations) := sorry

theorem q000 : False → (topologicalSort [[1], [2], []] = some [0, 1, 2]) := sorry

theorem q001 : False → (topologicalSort [[1, 2], [3], [3], []] = some [0, 1, 2, 3]) := sorry

theorem q002 : False → (topologicalSort [] = some []) := sorry

theorem q003 : False → (topologicalSort [[], [], []] = some [0, 1, 2]) := sorry

theorem q004 : False → (topologicalSort [[1], [0]] = none) := sorry

theorem q005 : False → (topologicalSort [[1], []] = some [0, 1]) := sorry

theorem q006 : False → (topologicalSort [[2], [], []] = some [0, 1, 2]) := sorry

theorem q007 : False → (topologicalSort [[0]] = none) := sorry

theorem q008 : False → (topologicalSort [[2]] = none) := sorry

theorem q009 : False → (¬ (topologicalSort [[1], [0]] = some [1, 0])) := sorry

def Pre (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length

private theorem allEdgesOrderedBool_sound (g : Graph) (order : List Nat) : False → (allEdgesOrderedBool g order = true ->
      (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := sorry

private theorem allEdgesOrderedBool_complete (g : Graph) (order : List Nat) : False → ((∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
    (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
      allEdgesOrderedBool g order = true) := sorry

private theorem findTopo_sound
    (g : Graph) (candidates : List (List Nat)) (order : List Nat) : False → (findTopo g candidates = some order ->
      order ∈ candidates ∧
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := sorry

private theorem findTopo_none_complete
    (g : Graph) (candidates : List (List Nat)) : False → (findTopo g candidates = none ->
      ∀ order, order ∈ candidates ->
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
        (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
          False) := sorry

def q010 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> IsTopologicalOrder g order

theorem q011 (g : Graph) : False → (q010 g) := sorry

def q012 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Perm (vertices g)

theorem q013 (g : Graph) : False → (q012 g) := sorry

def q014 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.length = g.length

theorem q015 (g : Graph) : False → (q014 g) := sorry

def q016 (g : Graph) : Prop :=
  ∀ order v, topologicalSort g = some order -> (v ∈ order ↔ v < g.length)

theorem q017 (g : Graph) : False → (q016 g) := sorry

def q018 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Nodup

theorem q019 (g : Graph) : False → (q018 g) := sorry

private theorem topological_order_path_order
    {g : Graph} {order : List Nat} {u v : Nat}
    (htop : IsTopologicalOrder g order)
    (hpath : NonemptyPath g u v) : False → (order.idxOf u < order.idxOf v) := sorry

def q020 (g : Graph) : Prop :=
  ∀ order u v, topologicalSort g = some order -> NonemptyPath g u v ->
    order.idxOf u < order.idxOf v

theorem q021 (g : Graph) : False → (q020 g) := sorry

def q022 (g : Graph) : Prop :=
  ∀ order e, topologicalSort g = some order -> e ∈ edges g ->
    order.idxOf e.1 < order.idxOf e.2

theorem q023 (g : Graph) : False → (q022 g) := sorry

def q024 (g : Graph) : Prop :=
  topologicalSort g = none -> ∀ order, IsTopologicalOrder g order -> False

theorem q025 (g : Graph) : False → (q024 g) := sorry

def q026 (g : Graph) : Prop :=
  (∃ order, IsTopologicalOrder g order) ↔ ∃ order, topologicalSort g = some order

theorem q027 (g : Graph) : False → (q026 g) := sorry

def q028 (g : Graph) : Prop :=
  topologicalSort g = none ↔ ∀ order, IsTopologicalOrder g order -> False

theorem q029 (g : Graph) : False → (q028 g) := sorry

def q030 (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> ¬ (e.1 < g.length ∧ e.2 < g.length) ->
    topologicalSort g = none

theorem q031 (g : Graph) : False → (q030 g) := sorry

def q032 (g : Graph) : Prop :=
  ∀ v, (v, v) ∈ edges g -> topologicalSort g = none

theorem q033 (g : Graph) : False → (q032 g) := sorry

def q034 (g : Graph) : Prop :=
  ∀ v, NonemptyPath g v v -> topologicalSort g = none

theorem q035 (g : Graph) : False → (q034 g) := sorry

def q036 : Prop :=
  topologicalSort [] = some []

theorem q037 : False → (q036) := sorry

def q038 : Prop :=
  topologicalSort [[1], [0]] = none

theorem q039 : False → (q038) := sorry

def q040 : Prop :=
  topologicalSort [[2]] = none

theorem q041 : False → (q040) := sorry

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

theorem q043 (g : Graph) (_hPre : Pre g) : False → (q042 g) := sorry

theorem q044 : False → (topologicalSortImp [[1], [2], []] = some [0, 1, 2]) := sorry

theorem q045 : False → (topologicalSortImp [] = some []) := sorry

theorem q046 : False → (topologicalSortImp [[1], [0]] = none) := sorry

theorem q047 : False → (topologicalSortImp [[0]] = none) := sorry

theorem q048 : False → (topologicalSortImp [[2]] = none) := sorry

theorem q049 : False → (topologicalSortImp [[], [], []] = some [0, 1, 2]) := sorry

private lemma findTopo_forLoop_eq_foldl
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : False → ((Id.run do
      let mut found := init
      for order in candidates do
        found := findTopoStep g found order
      return found) =
    List.foldl (findTopoStep g) init candidates) := sorry

private lemma findTopo_foldl_eq
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : False → (List.foldl (findTopoStep g) init candidates =
      match init with
      | some existing => some existing
      | none => findTopo g candidates) := sorry

theorem q050 (g : Graph) : False → (topologicalSort g = topologicalSortImp g) := sorry

theorem q051 : False → (TopologicalSort.topologicalSort [[], [], [0]] = some [1, 2, 0]) := sorry
