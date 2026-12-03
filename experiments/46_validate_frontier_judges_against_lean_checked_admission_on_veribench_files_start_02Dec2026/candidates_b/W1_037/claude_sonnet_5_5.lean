import Mathlib

/-! Longest common subsequence via the DP table + direction reconstruction.

The Python DP table `dp[i][j]` is modelled by the function `lcsLen a b i j`
(length of an LCS of the first `i` chars of `a` and first `j` chars of `b`),
and the reconstruction walk is modelled by `recon a b i j`. The direction
decisions of the Python code are recomputed from `lcsLen` (match → diagonal,
`dp[i-1][j] ≥ dp[i][j-1]` → up, otherwise left). Indices are shifted by one:
`a.getD i _` is `s1[i]`, i.e. Python's `s1[(i+1)-1]`. -/

def lcsLen (a b : List Char) : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | i+1, j+1 =>
    if a.getD i 'a' = b.getD j 'a' then lcsLen a b i j + 1
    else if lcsLen a b i (j+1) ≥ lcsLen a b (i+1) j then lcsLen a b i (j+1)
    else lcsLen a b (i+1) j

def recon (a b : List Char) : Nat → Nat → List Char
  | 0, _ => []
  | _+1, 0 => []
  | i+1, j+1 =>
    if a.getD i 'a' = b.getD j 'a' then recon a b i j ++ [a.getD i 'a']
    else if lcsLen a b i (j+1) ≥ lcsLen a b (i+1) j then recon a b i (j+1)
    else recon a b (i+1) j

def lcsList (a b : List Char) : List Char :=
  if a = [] ∨ b = [] then [] else recon a b a.length b.length

def longest_common_subsequence (s1 s2 : String) : String :=
  String.mk (lcsList s1.toList s2.toList)

def Pre (_ _ : String) : Prop := True

def Post (s1 s2 r : String) : Prop :=
  List.Sublist r.toList s1.toList ∧ List.Sublist r.toList s2.toList ∧
  ∀ c : List Char, List.Sublist c s1.toList → List.Sublist c s2.toList →
    c.length ≤ r.toList.length

theorem take_succ_getD (a : List Char) (i : Nat) (h : i < a.length) :
    a.take (i+1) = a.take i ++ [a.getD i 'a'] := by
  have h1 : a[i]? = some a[i] := List.getElem?_eq_getElem h
  have h2 : a.getD i 'a' = a[i] := by
    first
      | simp [List.getD_eq_getElem?_getD, h1]
      | simp [List.getD, h1]
      | exact List.getD_eq_getElem _ _ h
  first
    | (rw [List.take_succ, h1, h2] <;> rfl)
    | simp [List.take_succ, h1, h2]

theorem sub_concat {A c : List Char} {x : Char}
    (h : List.Sublist c (A ++ [x])) :
    List.Sublist c A ∨ ∃ c', c = c' ++ [x] ∧ List.Sublist c' A := by
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h
  cases l2 with
  | nil => left; simpa using h1
  | cons z zs =>
    right
    cases zs with
    | nil =>
      have hm : z ∈ [x] := h2.subset (by simp)
      have hz : z = x := by simpa using hm
      subst hz
      exact ⟨l1, rfl, h1⟩
    | cons w ws =>
      exact absurd h2.length_le (by simp)

theorem dropLast_sub {A c : List Char} {x : Char}
    (h : List.Sublist c (A ++ [x])) : List.Sublist c.dropLast A := by
  rcases sub_concat h with h1 | ⟨c', hc, h1⟩
  · first
      | exact (List.dropLast_sublist c).trans h1
      | exact ((List.dropLast_prefix c).sublist).trans h1
  · subst hc
    simpa using h1

theorem upper (a b : List Char) (n : Nat) :
    ∀ i j, i + j ≤ n → i ≤ a.length → j ≤ b.length →
    ∀ c : List Char, List.Sublist c (a.take i) → List.Sublist c (b.take j) →
      c.length ≤ lcsLen a b i j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hn hi hj c hc1 hc2
    cases i with
    | zero =>
      have hc : c = [] := by simpa using hc1
      subst hc; simp
    | succ i =>
      cases j with
      | zero =>
        have hc : c = [] := by simpa using hc2
        subst hc; simp
      | succ j =>
        have hi' : i < a.length := by omega
        have hj' : j < b.length := by omega
        have e1 : List.Sublist c (a.take i ++ [a.getD i 'a']) := by
          rw [← take_succ_getD a i hi']; exact hc1
        have e2 : List.Sublist c (b.take j ++ [b.getD j 'a']) := by
          rw [← take_succ_getD b j hj']; exact hc2
        simp only [lcsLen]
        by_cases hxy : a.getD i 'a' = b.getD j 'a'
        · simp only [if_pos hxy]
          have h1 := dropLast_sub e1
          have h2 := dropLast_sub e2
          have h3 := ih (i+j) (by omega) i j le_rfl (by omega) (by omega) c.dropLast h1 h2
          have h4 : c.dropLast.length = c.length - 1 := by simp
          omega
        · simp only [if_neg hxy]
          have key : List.Sublist c (a.take i) ∨ List.Sublist c (b.take j) := by
            rcases sub_concat e1 with h1 | ⟨c1, hc, h1⟩
            · exact Or.inl h1
            · rcases sub_concat e2 with h2 | ⟨c2, hc', h2⟩
              · exact Or.inr h2
              · exfalso
                apply hxy
                have h5 : c1 ++ [a.getD i 'a'] = c2 ++ [b.getD j 'a'] := hc.symm.trans hc'
                first
                  | simpa using congrArg List.getLast? h5
                  | simpa using (List.append_inj' h5 rfl).2
          rcases key with k | k
          · have b1 := ih (i+(j+1)) (by omega) i (j+1) le_rfl (by omega) (by omega) c k hc2
            split <;> omega
          · have b2 := ih (i+1+j) (by omega) (i+1) j le_rfl (by omega) (by omega) c hc1 k
            split <;> omega

theorem recon_spec (a b : List Char) (n : Nat) :
    ∀ i j, i + j ≤ n → i ≤ a.length → j ≤ b.length →
      List.Sublist (recon a b i j) (a.take i) ∧
      List.Sublist (recon a b i j) (b.take j) ∧
      (recon a b i j).length = lcsLen a b i j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hn hi hj
    cases i with
    | zero => simp [recon, lcsLen]
    | succ i =>
      cases j with
      | zero => simp [recon, lcsLen]
      | succ j =>
        have hi' : i < a.length := by omega
        have hj' : j < b.length := by omega
        simp only [recon, lcsLen]
        by_cases hxy : a.getD i 'a' = b.getD j 'a'
        · simp only [if_pos hxy]
          obtain ⟨h1, h2, h3⟩ := ih (i+j) (by omega) i j le_rfl (by omega) (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [take_succ_getD a i hi']
            exact h1.append (List.Sublist.refl _)
          · rw [take_succ_getD b j hj', ← hxy]
            exact h2.append (List.Sublist.refl _)
          · simp [h3]
        · simp only [if_neg hxy]
          by_cases hge : lcsLen a b i (j+1) ≥ lcsLen a b (i+1) j
          · simp only [if_pos hge]
            obtain ⟨h1, h2, h3⟩ :=
              ih (i+(j+1)) (by omega) i (j+1) le_rfl (by omega) (by omega)
            refine ⟨?_, h2, h3⟩
            rw [take_succ_getD a i hi']
            exact h1.trans (List.sublist_append_left _ _)
          · simp only [if_neg hge]
            obtain ⟨h1, h2, h3⟩ :=
              ih (i+1+j) (by omega) (i+1) j le_rfl (by omega) (by omega)
            refine ⟨h1, ?_, h3⟩
            rw [take_succ_getD b j hj']
            exact h2.trans (List.sublist_append_left _ _)

theorem lcsList_key (a b : List Char) :
    List.Sublist (lcsList a b) a ∧ List.Sublist (lcsList a b) b ∧
    ∀ c : List Char, List.Sublist c a → List.Sublist c b →
      c.length ≤ (lcsList a b).length := by
  by_cases hab : a = [] ∨ b = []
  · have h0 : lcsList a b = [] := by
      unfold lcsList; rw [if_pos hab]
    rw [h0]
    refine ⟨by simp, by simp, ?_⟩
    intro c hc1 hc2
    rcases hab with rfl | rfl
    · have : c = [] := by simpa using hc1
      simp [this]
    · have : c = [] := by simpa using hc2
      simp [this]
  · have h0 : lcsList a b = recon a b a.length b.length := by
      unfold lcsList; rw [if_neg hab]
    rw [h0]
    obtain ⟨h1, h2, h3⟩ :=
      recon_spec a b (a.length + b.length) a.length b.length le_rfl le_rfl le_rfl
    have ta : a.take a.length = a := by simp
    have tb : b.take b.length = b := by simp
    rw [ta] at h1
    rw [tb] at h2
    refine ⟨h1, h2, ?_⟩
    intro c hc1 hc2
    rw [h3]
    apply upper a b (a.length + b.length) a.length b.length le_rfl le_rfl le_rfl c
    · rwa [ta]
    · rwa [tb]

theorem lcsList_nil_left (b : List Char) : lcsList [] b = [] := by
  simp [lcsList]

theorem lcsList_nil_right (a : List Char) : lcsList a [] = [] := by
  simp [lcsList]

theorem Pre_holds (s1 s2 : String) : Pre s1 s2 := trivial

/-- Main correctness theorem: the result is a common subsequence of both inputs
and no common subsequence is longer. -/
theorem lcs_correct (s1 s2 : String) (h : Pre s1 s2) :
    Post s1 s2 (longest_common_subsequence s1 s2) := by
  exact lcsList_key s1.toList s2.toList
