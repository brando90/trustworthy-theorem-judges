import Mathlib

/-- Character-list implementation of Python's `str.startswith`. -/
def listStartsWith : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, x :: xs => if p = x then listStartsWith ps xs else false

/-- `redirect_url.startswith("https://" + allowed_host)` -/
def safeRedirect (redirectUrl allowedHost : String) : Bool :=
  listStartsWith ("https://" ++ allowedHost).toList redirectUrl.toList

def Pre (_redirectUrl _allowedHost : String) : Prop := True

/-- The result is true iff the URL is `"https://" ++ allowedHost` followed by some remainder. -/
def Post (redirectUrl allowedHost : String) (r : Bool) : Prop :=
  r = true ↔ ∃ rest : List Char,
    redirectUrl.toList = ("https://" ++ allowedHost).toList ++ rest

theorem lsw_iff : ∀ (p l : List Char),
    listStartsWith p l = true ↔ ∃ r, l = p ++ r
  | [], l => by simp [listStartsWith]
  | a :: ps, [] => by simp [listStartsWith]
  | a :: ps, x :: xs => by
    by_cases h : a = x
    · subst h
      simp [listStartsWith, lsw_iff ps xs]
    · have this : ¬ ∃ r, x :: xs = a :: ps ++ r := by
        rintro ⟨r, hr⟩
        simp at hr
        exact h hr.1.symm
      simp only [listStartsWith, if_neg h]
      constructor
      · intro h'
        cases h'
      · intro h'
        exact absurd h' this

theorem safeRedirect_correct (redirectUrl allowedHost : String)
    (h : Pre redirectUrl allowedHost) :
    Post redirectUrl allowedHost (safeRedirect redirectUrl allowedHost) := by
  unfold Post safeRedirect
  rw [lsw_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, hr⟩

theorem safeRedirect_append (allowedHost rest : String) :
    safeRedirect (("https://" ++ allowedHost) ++ rest) allowedHost = true := by
  unfold safeRedirect
  rw [lsw_iff]
  exact ⟨rest.toList, by simp⟩

theorem safeRedirect_self (allowedHost : String) :
    safeRedirect ("https://" ++ allowedHost) allowedHost = true := by
  unfold safeRedirect
  rw [lsw_iff]
  exact ⟨[], by simp⟩
