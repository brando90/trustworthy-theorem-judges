import Mathlib

def IsTopologicalOrder (g : Graph) (order : List Nat) : Prop :=
  order ∈ (vertices g).permutations ∧
    (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
    ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2

theorem mem_candidateOrders (g : Graph) (order : List Nat) : (([] : List Nat).length + 1 = 0) → (order ∈ candidateOrders g ↔ order ∈ (vertices g).permutations) := sorry

theorem q000 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1], [2], []] = some [0, 1, 2]) := sorry

theorem q001 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1, 2], [3], [3], []] = some [0, 1, 2, 3]) := sorry

theorem q002 : (([] : List Nat).length + 1 = 0) → (topologicalSort [] = some []) := sorry

theorem q003 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[], [], []] = some [0, 1, 2]) := sorry

theorem q004 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1], [0]] = none) := sorry

theorem q005 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[1], []] = some [0, 1]) := sorry

theorem q006 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[2], [], []] = some [0, 1, 2]) := sorry

theorem q007 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[0]] = none) := sorry

theorem q008 : (([] : List Nat).length + 1 = 0) → (topologicalSort [[2]] = none) := sorry

theorem q009 : (([] : List Nat).length + 1 = 0) → (¬ (topologicalSort [[1], [0]] = some [1, 0])) := sorry

def Pre (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length

private theorem allEdgesOrderedBool_sound (g : Graph) (order : List Nat) : (([] : List Nat).length + 1 = 0) → (allEdgesOrderedBool g order = true ->
      (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := sorry

private theorem allEdgesOrderedBool_complete (g : Graph) (order : List Nat) : (([] : List Nat).length + 1 = 0) → ((∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
    (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
      allEdgesOrderedBool g order = true) := sorry

private theorem findTopo_sound
    (g : Graph) (candidates : List (List Nat)) (order : List Nat) : (([] : List Nat).length + 1 = 0) → (findTopo g candidates = some order ->
      order ∈ candidates ∧
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ∧
        ∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) := sorry

private theorem findTopo_none_complete
    (g : Graph) (candidates : List (List Nat)) : (([] : List Nat).length + 1 = 0) → (findTopo g candidates = none ->
      ∀ order, order ∈ candidates ->
        (∀ e, e ∈ edges g -> e.1 < g.length ∧ e.2 < g.length) ->
        (∀ e, e ∈ edges g -> order.idxOf e.1 < order.idxOf e.2) ->
          False) := sorry

def q010 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> IsTopologicalOrder g order

theorem q011 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q010 g) := sorry

def q012 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Perm (vertices g)

theorem q013 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q012 g) := sorry

def q014 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.length = g.length

theorem q015 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q014 g) := sorry

def q016 (g : Graph) : Prop :=
  ∀ order v, topologicalSort g = some order -> (v ∈ order ↔ v < g.length)

theorem q017 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q016 g) := sorry

def q018 (g : Graph) : Prop :=
  ∀ order, topologicalSort g = some order -> order.Nodup

theorem q019 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q018 g) := sorry

private theorem topological_order_path_order
    {g : Graph} {order : List Nat} {u v : Nat}
    (htop : IsTopologicalOrder g order)
    (hpath : NonemptyPath g u v) : (([] : List Nat).length + 1 = 0) → (order.idxOf u < order.idxOf v) := sorry

def q020 (g : Graph) : Prop :=
  ∀ order u v, topologicalSort g = some order -> NonemptyPath g u v ->
    order.idxOf u < order.idxOf v

theorem q021 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q020 g) := sorry

def q022 (g : Graph) : Prop :=
  ∀ order e, topologicalSort g = some order -> e ∈ edges g ->
    order.idxOf e.1 < order.idxOf e.2

theorem q023 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q022 g) := sorry

def q024 (g : Graph) : Prop :=
  topologicalSort g = none -> ∀ order, IsTopologicalOrder g order -> False

theorem q025 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q024 g) := sorry

def q026 (g : Graph) : Prop :=
  (∃ order, IsTopologicalOrder g order) ↔ ∃ order, topologicalSort g = some order

theorem q027 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q026 g) := sorry

def q028 (g : Graph) : Prop :=
  topologicalSort g = none ↔ ∀ order, IsTopologicalOrder g order -> False

theorem q029 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q028 g) := sorry

def q030 (g : Graph) : Prop :=
  ∀ e, e ∈ edges g -> ¬ (e.1 < g.length ∧ e.2 < g.length) ->
    topologicalSort g = none

theorem q031 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q030 g) := sorry

def q032 (g : Graph) : Prop :=
  ∀ v, (v, v) ∈ edges g -> topologicalSort g = none

theorem q033 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q032 g) := sorry

def q034 (g : Graph) : Prop :=
  ∀ v, NonemptyPath g v v -> topologicalSort g = none

theorem q035 (g : Graph) : (([] : List Nat).length + 1 = 0) → (q034 g) := sorry

def q036 : Prop :=
  topologicalSort [] = some []

theorem q037 : (([] : List Nat).length + 1 = 0) → (q036) := sorry

def q038 : Prop :=
  topologicalSort [[1], [0]] = none

theorem q039 : (([] : List Nat).length + 1 = 0) → (q038) := sorry

def q040 : Prop :=
  topologicalSort [[2]] = none

theorem q041 : (([] : List Nat).length + 1 = 0) → (q040) := sorry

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

theorem q043 (g : Graph) (_hPre : Pre g) : (([] : List Nat).length + 1 = 0) → (q042 g) := sorry

theorem q044 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[1], [2], []] = some [0, 1, 2]) := sorry

theorem q045 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [] = some []) := sorry

theorem q046 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[1], [0]] = none) := sorry

theorem q047 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[0]] = none) := sorry

theorem q048 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[2]] = none) := sorry

theorem q049 : (([] : List Nat).length + 1 = 0) → (topologicalSortImp [[], [], []] = some [0, 1, 2]) := sorry

private lemma findTopo_forLoop_eq_foldl
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : (([] : List Nat).length + 1 = 0) → ((Id.run do
      let mut found := init
      for order in candidates do
        found := findTopoStep g found order
      return found) =
    List.foldl (findTopoStep g) init candidates) := sorry

private lemma findTopo_foldl_eq
    (g : Graph) (candidates : List (List Nat))
    (init : Option (List Nat)) : (([] : List Nat).length + 1 = 0) → (List.foldl (findTopoStep g) init candidates =
      match init with
      | some existing => some existing
      | none => findTopo g candidates) := sorry

theorem q050 (g : Graph) : (([] : List Nat).length + 1 = 0) → (topologicalSort g = topologicalSortImp g) := sorry

theorem q051 : (([] : List Nat).length + 1 = 0) → (TopologicalSort.topologicalSort [[], [], [0]] = some [1, 2, 0]) := sorry
