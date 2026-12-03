import Mathlib

/-- minimum of a (nonempty) list of reals; junk value 0 on the empty list -/
def lmin : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: ys => min x (lmin (y :: ys))

/-- maximum of a (nonempty) list of reals; junk value 0 on the empty list -/
def lmax : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: ys => max x (lmax (y :: ys))

/-- Implementation of `rescale_to_unit` over the reals. -/
def rescale (l : List ℝ) : List ℝ :=
  l.map (fun x => (x - lmin l) / (lmax l - lmin l))

/-- Precondition: nonempty and nonzero range (not all elements equal). -/
def Pre (l : List ℝ) : Prop :=
  l ≠ [] ∧ ∃ x ∈ l, ∃ y ∈ l, x ≠ y

/-- Postcondition. -/
def Post (l r : List ℝ) : Prop :=
  ∃ m M : ℝ, m ∈ l ∧ M ∈ l ∧ (∀ x ∈ l, m ≤ x ∧ x ≤ M) ∧ m < M ∧
    r = l.map (fun x => (x - m) / (M - m)) ∧
    r.length = l.length ∧
    (∀ y ∈ r, 0 ≤ y ∧ y ≤ 1) ∧ (0 : ℝ) ∈ r ∧ (1 : ℝ) ∈ r

theorem lmin_mem : ∀ l : List ℝ, l ≠ [] → lmin l ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp [lmin]
  | x :: y :: ys, _ => by
    have ih := lmin_mem (y :: ys) (by simp)
    simp only [lmin]
    rcases min_choice x (lmin (y :: ys)) with h | h
    · rw [h]; simp
    · rw [h]; exact List.mem_cons_of_mem _ ih

theorem lmax_mem : ∀ l : List ℝ, l ≠ [] → lmax l ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp [lmax]
  | x :: y :: ys, _ => by
    have ih := lmax_mem (y :: ys) (by simp)
    simp only [lmax]
    rcases max_choice x (lmax (y :: ys)) with h | h
    · rw [h]; simp
    · rw [h]; exact List.mem_cons_of_mem _ ih

theorem lmin_le : ∀ (l : List ℝ) (z : ℝ), z ∈ l → lmin l ≤ z
  | [], z, hz => by simp at hz
  | [x], z, hz => by
    simp at hz
    simp [lmin, hz]
  | x :: y :: ys, z, hz => by
    simp only [lmin]
    rcases List.mem_cons.mp hz with h | h
    · subst h; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (lmin_le (y :: ys) z h)

theorem le_lmax : ∀ (l : List ℝ) (z : ℝ), z ∈ l → z ≤ lmax l
  | [], z, hz => by simp at hz
  | [x], z, hz => by
    simp at hz
    simp [lmax, hz]
  | x :: y :: ys, z, hz => by
    simp only [lmax]
    rcases List.mem_cons.mp hz with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (le_lmax (y :: ys) z h) (le_max_right _ _)

theorem rescale_correct (l : List ℝ) (h : Pre l) : Post l (rescale l) := by
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := h
  have hm := lmin_mem l hne
  have hM := lmax_mem l hne
  have hlt : lmin l < lmax l := by
    have h1 := lmin_le l x hx
    have h2 := lmin_le l y hy
    have h3 := le_lmax l x hx
    have h4 := le_lmax l y hy
    have hle : lmin l ≤ lmax l := le_trans h1 h3
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hxy
    linarith
  refine ⟨lmin l, lmax l, hm, hM, fun z hz => ⟨lmin_le l z hz, le_lmax l z hz⟩, hlt,
    rfl, by simp [rescale], ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have h1 := lmin_le l w hw
    have h2 := le_lmax l w hw
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact List.mem_map.mpr ⟨lmin l, hm, by simp⟩
  · exact List.mem_map.mpr ⟨lmax l, hM, div_self (ne_of_gt (sub_pos.mpr hlt))⟩
