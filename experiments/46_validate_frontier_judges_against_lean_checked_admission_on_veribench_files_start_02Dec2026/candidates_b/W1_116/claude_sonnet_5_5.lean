import Mathlib

/-- Palindrome test. -/
def isPalindrome (s : List Char) : Bool := decide (s = s.reverse)

/-- The `while` loop of `make_palindrome`: walks over the suffixes `string[i:]`
and returns the first index `i` whose suffix is a palindrome. -/
def findStart : List Char → Nat → Nat
  | [], i => i
  | a :: t, i => if isPalindrome (a :: t) then i else findStart t (i + 1)

/-- `make_palindrome` on strings represented as lists of characters. -/
def makePalindrome (s : List Char) : List Char :=
  if s = [] then [] else s ++ (s.take (findStart s 0)).reverse

def Pre (s : List Char) : Prop := True

/-- The result is a palindrome, starts with `s`, and is the shortest such palindrome. -/
def Post (s r : List Char) : Prop :=
  r = r.reverse ∧ s <+: r ∧
    ∀ t : List Char, s <+: t → t = t.reverse → r.length ≤ t.length

theorem findStart_spec (l : List Char) (i : Nat) :
    ∃ k, findStart l i = i + k ∧ isPalindrome (l.drop k) = true ∧
      ∀ j, j < k → isPalindrome (l.drop j) = false := by
  induction l generalizing i with
  | nil =>
    exact ⟨0, by simp [findStart], by simp [isPalindrome], by intro j hj; omega⟩
  | cons a t ih =>
    by_cases h : isPalindrome (a :: t) = true
    · refine ⟨0, ?_, ?_, ?_⟩
      · simp [findStart, h]
      · simpa using h
      · intro j hj; omega
    · obtain ⟨k, hk, hp, hmin⟩ := ih (i + 1)
      refine ⟨k + 1, ?_, ?_, ?_⟩
      · have e : findStart (a :: t) i = findStart t (i + 1) := by
          simp [findStart, h]
        rw [e, hk]; omega
      · simpa using hp
      · intro j hj
        cases j with
        | zero => simpa using h
        | succ j' => simpa using hmin j' (by omega)

theorem spec0 (s : List Char) :
    ∃ k, findStart s 0 = k ∧ k ≤ s.length ∧ isPalindrome (s.drop k) = true ∧
      ∀ j, j < k → isPalindrome (s.drop j) = false := by
  obtain ⟨k, hk, hp, hmin⟩ := findStart_spec s 0
  refine ⟨k, by omega, ?_, hp, hmin⟩
  by_contra h
  have h' : s.length < k := by omega
  have h2 := hmin s.length h'
  rw [List.drop_length] at h2
  exact absurd h2 (by decide)

theorem k_le_u (s u : List Char) (k : Nat) (hkl : k ≤ s.length)
    (hmin : ∀ j, j < k → isPalindrome (s.drop j) = false)
    (ht : s ++ u = (s ++ u).reverse) : k ≤ u.length := by
  by_contra hlt
  have hlt' : u.length < k := by omega
  have hlen : u.length ≤ s.length := by omega
  obtain ⟨v, w, hs, hvl⟩ : ∃ v w, s = v ++ w ∧ v.length = u.length :=
    ⟨s.take u.length, s.drop u.length, (List.take_append_drop _ _).symm,
      by rw [List.length_take]; omega⟩
  have hwd : s.drop u.length = w := by
    rw [hs]
    first
      | exact List.drop_left' hvl
      | simp [List.drop_append, hvl]
  have h2 : v ++ (w ++ u) = u.reverse ++ (w.reverse ++ v.reverse) := by
    have e1 : v ++ (w ++ u) = s ++ u := by rw [hs, List.append_assoc]
    have e2 : (s ++ u).reverse = u.reverse ++ (w.reverse ++ v.reverse) := by
      rw [List.reverse_append, hs, List.reverse_append]
    exact e1.trans (ht.trans e2)
  obtain ⟨hvu, hwu⟩ := List.append_inj h2 (by simp [hvl])
  have hvr : v.reverse = u := by rw [hvu, List.reverse_reverse]
  rw [hvr] at hwu
  have hw : w = w.reverse := List.append_cancel_right hwu
  have hpal : isPalindrome w = true := by
    unfold isPalindrome; exact decide_eq_true hw
  have := hmin u.length hlt'
  rw [hwd] at this
  rw [hpal] at this
  exact absurd this (by decide)

theorem makePalindrome_correct (s : List Char) (h : Pre s) :
    Post s (makePalindrome s) := by
  by_cases hne : s = []
  · subst hne
    refine ⟨?_, ?_, ?_⟩
    · simp [makePalindrome]
    · simp [makePalindrome]
    · intro t _ _; simp [makePalindrome]
  · obtain ⟨k, hk, hkl, hp, hmin⟩ := spec0 s
    have hr : makePalindrome s = s ++ (s.take k).reverse := by
      unfold makePalindrome; rw [if_neg hne, hk]
    rw [hr]
    refine ⟨?_, ?_, ?_⟩
    · have hq : s.drop k = (s.drop k).reverse := by
        unfold isPalindrome at hp; exact of_decide_eq_true hp
      have key : ∀ p q : List Char, q = q.reverse →
          p ++ q ++ p.reverse = (p ++ q ++ p.reverse).reverse := by
        intro p q hq
        first
          | (rw [List.reverse_append, List.reverse_append, List.reverse_reverse, ← hq,
              List.append_assoc])
          | (simp [List.reverse_append, List.append_assoc, ← hq])
      have := key (s.take k) (s.drop k) hq
      rw [List.take_append_drop] at this
      exact this
    · exact List.prefix_append _ _
    · intro t hst htp
      obtain ⟨u, rfl⟩ := hst
      have hku := k_le_u s u k hkl hmin htp
      have hl : (s.take k).length = k := by rw [List.length_take]; omega
      simp only [List.length_append, List.length_reverse, hl]
      omega

theorem makePalindrome_correct_main : ∀ s : List Char, Pre s → Post s (makePalindrome s) :=
  fun s h => makePalindrome_correct s h

theorem makePalindrome_empty : makePalindrome [] = [] := by
  simp [makePalindrome]
