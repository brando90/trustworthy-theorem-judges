import Mathlib

/-! Formalization of `separate_paren_groups` (HumanEval/1). -/

/-- Contribution of a character to the running parenthesis depth. -/
def parenDelta (c : Char) : Int :=
  if c = '(' then 1 else if c = ')' then -1 else 0

/-- Depth (net number of open parentheses) of a list of characters. -/
def depthOf (l : List Char) : Int := (l.map parenDelta).sum

def isParen (c : Char) : Bool := decide (c = '(' ∨ c = ')')

/-- The loop of the Python function, as a recursion over the characters.
`d` is `current_depth`, `cur` is `current_string`; the result list is built in order. -/
def sepGo : List Char → Int → List Char → List String
  | [], _, _ => []
  | c :: cs, d, cur =>
    if c = '(' then sepGo cs (d + 1) (cur ++ [c])
    else if c = ')' then
      if d - 1 = 0 then String.mk (cur ++ [c]) :: sepGo cs (d - 1) []
      else sepGo cs (d - 1) (cur ++ [c])
    else sepGo cs d cur

def separate_paren_groups (s : String) : List String := sepGo s.toList 0 []

/-- Precondition: the parentheses of the input are balanced. -/
def Pre (s : String) : Prop :=
  (∀ n, 0 ≤ depthOf (s.toList.take n)) ∧ depthOf s.toList = 0

/-- A primitive balanced group: nonempty, only parentheses, balanced, and depth is
strictly positive on every proper nonempty prefix. -/
def PrimGroup (g : List Char) : Prop :=
  g ≠ [] ∧ depthOf g = 0 ∧
  (∀ n, 0 < n → n < g.length → 0 < depthOf (g.take n)) ∧
  ∀ x ∈ g, isParen x = true

/-- Postcondition: the concatenation of the groups is the input with non-parenthesis
characters removed, and each group is a primitive balanced group. -/
def Post (s : String) (r : List String) : Prop :=
  (r.map String.toList).flatten = s.toList.filter isParen ∧
  ∀ g ∈ r, PrimGroup g.toList

theorem depthOf_nil : depthOf [] = 0 := by simp [depthOf]

theorem depthOf_cons (c : Char) (l : List Char) :
    depthOf (c :: l) = parenDelta c + depthOf l := by simp [depthOf]

theorem depthOf_append (a b : List Char) :
    depthOf (a ++ b) = depthOf a + depthOf b := by simp [depthOf]

theorem depthOf_singleton (c : Char) : depthOf [c] = parenDelta c := by simp [depthOf]

theorem toList_mk (l : List Char) : (String.mk l).toList = l := rfl

def CurInv (cur : List Char) (d : Int) : Prop :=
  (∀ x ∈ cur, isParen x = true) ∧ depthOf cur = d ∧
  ∀ n, 0 < n → n ≤ cur.length → 0 < depthOf (cur.take n)

theorem curInv_nil : CurInv [] 0 := by
  refine ⟨by simp, by simp [depthOf], ?_⟩
  intro n h1 h2
  simp at h2
  omega

theorem curInv_nil_of_zero (cur : List Char) (h : CurInv cur 0) : cur = [] := by
  by_contra hne
  have hpos : 0 < cur.length := by
    cases cur with
    | nil => exact absurd rfl hne
    | cons a t => simp
  have h3 := h.2.2 cur.length hpos le_rfl
  rw [List.take_length, h.2.1] at h3
  exact lt_irrefl _ h3

theorem parens_snoc (cur : List Char) (c : Char)
    (hp : ∀ x ∈ cur, isParen x = true) (hc : isParen c = true) :
    ∀ x ∈ cur ++ [c], isParen x = true := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hp x hx
  · rw [List.mem_singleton.mp hx]; exact hc

theorem snoc_prefix (cur : List Char) (c : Char)
    (hpos : ∀ n, 0 < n → n ≤ cur.length → 0 < depthOf (cur.take n))
    (hlast : 0 < depthOf (cur ++ [c])) :
    ∀ n, 0 < n → n ≤ (cur ++ [c]).length → 0 < depthOf ((cur ++ [c]).take n) := by
  intro n hn hle
  by_cases h : n ≤ cur.length
  · rw [List.take_append_of_le_length h]; exact hpos n hn h
  · have hlen : (cur ++ [c]).length = n := by
      rw [List.length_append, List.length_singleton] at hle ⊢
      omega
    rw [← hlen, List.take_length]
    exact hlast

theorem sepGo_spec : ∀ (cs : List Char) (d : Int) (cur : List Char),
    CurInv cur d → (∀ n, 0 ≤ d + depthOf (cs.take n)) → d + depthOf cs = 0 →
    ((sepGo cs d cur).map String.toList).flatten = cur ++ cs.filter isParen ∧
    ∀ g ∈ sepGo cs d cur, PrimGroup g.toList := by
  intro cs
  induction cs with
  | nil =>
    intro d cur hinv hpre hend
    have hd : d = 0 := by rw [depthOf_nil] at hend; omega
    subst hd
    have := curInv_nil_of_zero cur hinv
    subst this
    simp [sepGo]
  | cons c cs ih =>
    intro d cur hinv hpre hend
    have hcons : ∀ n, 0 ≤ d + parenDelta c + depthOf (cs.take n) := by
      intro n
      have := hpre (n + 1)
      rw [List.take_succ_cons, depthOf_cons] at this
      linarith
    have hend' : d + parenDelta c + depthOf cs = 0 := by
      rw [depthOf_cons] at hend; linarith
    have hd0 : 0 ≤ d := by
      have := hpre 0
      rw [List.take_zero, depthOf_nil] at this
      linarith
    have hnn : 0 ≤ d + parenDelta c := by
      have := hcons 0
      rw [List.take_zero, depthOf_nil] at this
      linarith
    obtain ⟨hp, hdep, hpos⟩ := hinv
    by_cases h1 : c = '('
    · have hdelta : parenDelta c = 1 := by unfold parenDelta; rw [if_pos h1]
      have hpc : isParen c = true := by simp [isParen, h1]
      have hgo : sepGo (c :: cs) d cur = sepGo cs (d + 1) (cur ++ [c]) := by
        simp only [sepGo]; rw [if_pos h1]
      rw [hgo]
      have hlast : 0 < depthOf (cur ++ [c]) := by
        rw [depthOf_append, depthOf_singleton]; omega
      have key := ih (d + 1) (cur ++ [c])
        ⟨parens_snoc cur c hp hpc,
         by rw [depthOf_append, depthOf_singleton]; omega,
         snoc_prefix cur c hpos hlast⟩
        (by intro n; have := hcons n; rw [hdelta] at this; linarith)
        (by rw [hdelta] at hend'; linarith)
      obtain ⟨h1', h2'⟩ := key
      refine ⟨?_, h2'⟩
      rw [h1']
      simp [List.filter_cons, hpc]
    · by_cases h2 : c = ')'
      · have hdelta : parenDelta c = -1 := by
          unfold parenDelta; rw [if_neg h1, if_pos h2]
        have hpc : isParen c = true := by simp [isParen, h2]
        have hgo : sepGo (c :: cs) d cur =
            if d - 1 = 0 then String.mk (cur ++ [c]) :: sepGo cs (d - 1) []
            else sepGo cs (d - 1) (cur ++ [c]) := by
          simp only [sepGo]; rw [if_neg h1, if_pos h2]
        have hdn : 0 ≤ d - 1 := by rw [hdelta] at hnn; linarith
        rw [hgo]
        by_cases hz : d - 1 = 0
        · rw [if_pos hz]
          have key := ih (d - 1) []
            (by rw [hz]; exact curInv_nil)
            (by intro n; have := hcons n; rw [hdelta] at this; linarith)
            (by rw [hdelta] at hend'; linarith)
          obtain ⟨h1', h2'⟩ := key
          have hprim : PrimGroup (cur ++ [c]) := by
            refine ⟨by simp, ?_, ?_, parens_snoc cur c hp hpc⟩
            · rw [depthOf_append, depthOf_singleton]; omega
            · intro n hn hlt
              rw [List.length_append, List.length_singleton] at hlt
              rw [List.take_append_of_le_length (by omega)]
              exact hpos n hn (by omega)
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.flatten_cons, h1']
            simp [toList_mk, List.filter_cons, hpc]
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hprim
            · exact h2' g hg
        · rw [if_neg hz]
          have hdpos : 0 < d - 1 := by omega
          have hlast : 0 < depthOf (cur ++ [c]) := by
            rw [depthOf_append, depthOf_singleton]; omega
          have key := ih (d - 1) (cur ++ [c])
            ⟨parens_snoc cur c hp hpc,
             by rw [depthOf_append, depthOf_singleton]; omega,
             snoc_prefix cur c hpos hlast⟩
            (by intro n; have := hcons n; rw [hdelta] at this; linarith)
            (by rw [hdelta] at hend'; linarith)
          obtain ⟨h1', h2'⟩ := key
          refine ⟨?_, h2'⟩
          rw [h1']
          simp [List.filter_cons, hpc]
      · have hdelta : parenDelta c = 0 := by
          unfold parenDelta; rw [if_neg h1, if_neg h2]
        have hpc : isParen c = false := by simp [isParen, h1, h2]
        have hgo : sepGo (c :: cs) d cur = sepGo cs d cur := by
          simp only [sepGo]; rw [if_neg h1, if_neg h2]
        rw [hgo]
        have key := ih d cur ⟨hp, hdep, hpos⟩
          (by intro n; have := hcons n; rw [hdelta] at this; linarith)
          (by rw [hdelta] at hend'; linarith)
        obtain ⟨h1', h2'⟩ := key
        refine ⟨?_, h2'⟩
        rw [h1']
        simp [List.filter_cons, hpc]

/-- Main correctness theorem. -/
theorem separate_paren_groups_correct (s : String) (h : Pre s) :
    Post s (separate_paren_groups s) := by
  obtain ⟨h1, h2⟩ := h
  have key := sepGo_spec s.toList 0 [] curInv_nil
    (by intro n; have := h1 n; omega)
    (by have := h2; omega)
  obtain ⟨a, b⟩ := key
  exact ⟨a.trans (List.nil_append _), b⟩

/-- Every returned group is balanced. -/
theorem separate_paren_groups_balanced (s : String) (h : Pre s) :
    ∀ g ∈ separate_paren_groups s, depthOf g.toList = 0 := by
  intro g hg
  exact ((separate_paren_groups_correct s h).2 g hg).2.1

/-- The empty input gives the empty list. -/
theorem separate_paren_groups_empty : separate_paren_groups (String.mk []) = [] := rfl
