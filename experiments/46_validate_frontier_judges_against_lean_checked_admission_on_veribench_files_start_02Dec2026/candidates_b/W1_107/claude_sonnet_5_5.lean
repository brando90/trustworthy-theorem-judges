import Mathlib

/-- Entries at even indices (Python `l[::2]`). -/
def evensOf : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: _ :: t => x :: evensOf t

/-- Entries at odd indices (Python `l[1::2]`). -/
def oddsOf : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | _ :: y :: t => y :: oddsOf t

/-- Python's `for e, o in zip(evens, odds): ans.extend([e, o])`. -/
def zipPairs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | e :: es, o :: os => e :: o :: zipPairs es os

/-- Python's `evens[-1]` (for nonempty lists; default 0 for empty). -/
def lastOr : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | _ :: y :: t => lastOr (y :: t)

/-- The implementation of `sort_even`. -/
def sortEven (l : List ℤ) : List ℤ :=
  let evens := evensOf l
  let odds := oddsOf l
  let evens' := List.insertionSort (· ≤ ·) evens
  let ans := zipPairs evens' odds
  if evens'.length > odds.length then ans ++ [lastOr evens'] else ans

/-- Helper: the rebuilding part of the algorithm. -/
def build (es os : List ℤ) : List ℤ :=
  if os.length < es.length then zipPairs es os ++ [lastOr es] else zipPairs es os

/-- Precondition: none. -/
def Pre (_l : List ℤ) : Prop := True

/-- Postcondition: same length, odd-index entries identical, even-index entries
sorted and a permutation of the original even-index entries. -/
def Post (l r : List ℤ) : Prop :=
  r.length = l.length ∧ oddsOf r = oddsOf l ∧
  List.Pairwise (· ≤ ·) (evensOf r) ∧ (evensOf r).Perm (evensOf l)

theorem len_split : ∀ l : List ℤ, (evensOf l).length + (oddsOf l).length = l.length
  | [] => by simp [evensOf, oddsOf]
  | [x] => by simp [evensOf, oddsOf]
  | x :: y :: t => by
    have := len_split t
    simp only [evensOf, oddsOf, List.length_cons]
    omega

theorem len_rel : ∀ l : List ℤ,
    (oddsOf l).length ≤ (evensOf l).length ∧ (evensOf l).length ≤ (oddsOf l).length + 1
  | [] => by simp [evensOf, oddsOf]
  | [x] => by simp [evensOf, oddsOf]
  | x :: y :: t => by
    have := len_rel t
    simp only [evensOf, oddsOf, List.length_cons]
    omega

theorem lastOr_cons (e : ℤ) (es : List ℤ) (h : es ≠ []) : lastOr (e :: es) = lastOr es := by
  cases es with
  | nil => exact absurd rfl h
  | cons a t => simp [lastOr]

theorem build_spec : ∀ (es os : List ℤ), os.length ≤ es.length → es.length ≤ os.length + 1 →
    evensOf (build es os) = es ∧ oddsOf (build es os) = os := by
  intro es
  induction es with
  | nil =>
    intro os h1 h2
    cases os with
    | nil => simp [build, zipPairs, evensOf, oddsOf]
    | cons o os => simp at h1
  | cons e es ih =>
    intro os h1 h2
    cases os with
    | nil =>
      cases es with
      | nil => simp [build, zipPairs, lastOr, evensOf, oddsOf]
      | cons a t => simp at h2
    | cons o os =>
      have h1' : os.length ≤ es.length := by simpa using h1
      have h2' : es.length ≤ os.length + 1 := by simpa using h2
      obtain ⟨a, b⟩ := ih os h1' h2'
      have hb : build (e :: es) (o :: os) = e :: o :: build es os := by
        by_cases hc : os.length < es.length
        · have hne : es ≠ [] := by
            intro h
            subst h
            simp at hc
          simp [build, zipPairs, hc, lastOr_cons e es hne]
        · simp [build, zipPairs, hc]
      rw [hb]
      simp [evensOf, oddsOf, a, b]

theorem post_build (l es : List ℤ) (hp : es.Perm (evensOf l))
    (hs : List.Pairwise (· ≤ ·) es) : Post l (build es (oddsOf l)) := by
  have hlen := len_rel l
  have hl2 := hp.length_eq
  obtain ⟨a, b⟩ := build_spec es (oddsOf l) (by omega) (by omega)
  have h1 := len_split (build es (oddsOf l))
  have h2 := len_split l
  rw [a, b] at h1
  unfold Post
  refine ⟨by omega, b, by rw [a]; exact hs, by rw [a]; exact hp⟩

theorem sortEven_eq_build (l : List ℤ) :
    sortEven l = build (List.insertionSort (· ≤ ·) (evensOf l)) (oddsOf l) := rfl

/-- Main correctness theorem. -/
theorem sortEven_correct (l : List ℤ) (h : Pre l) : Post l (sortEven l) := by
  have hperm : (List.insertionSort (· ≤ ·) (evensOf l)).Perm (evensOf l) := by
    first
      | exact List.perm_insertionSort _ (evensOf l)
      | exact List.perm_insertionSort (evensOf l)
  have hs : List.Pairwise (· ≤ ·) (List.insertionSort (· ≤ ·) (evensOf l)) := by
    first
      | exact List.sorted_insertionSort (· ≤ ·) (evensOf l)
      | exact List.sorted_insertionSort _ (evensOf l)
      | exact List.sorted_insertionSort (evensOf l)
      | exact List.pairwise_insertionSort _ (evensOf l)
      | exact List.pairwise_insertionSort (evensOf l)
  rw [sortEven_eq_build]
  exact post_build l _ hperm hs

theorem sortEven_length (l : List ℤ) : (sortEven l).length = l.length :=
  (sortEven_correct l trivial).1

theorem sortEven_odds (l : List ℤ) : oddsOf (sortEven l) = oddsOf l :=
  (sortEven_correct l trivial).2.1
