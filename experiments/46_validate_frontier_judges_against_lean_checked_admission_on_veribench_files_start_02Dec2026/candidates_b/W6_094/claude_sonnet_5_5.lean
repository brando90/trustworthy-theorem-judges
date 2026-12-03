import Mathlib

abbrev Db := List (Int × String)

def dbGet (db : Db) (k : Int) : Option String :=
  (db.find? (fun p => p.1 == k)).map (fun p => p.2)

def unsafe_per_user_ticket (service_token : Int) (user_id : Int)
    (ticket : Int) (db : Db) : Option String :=
  dbGet db user_id

def Pre (service_token : Int) (user_id : Int) (ticket : Int) (db : Db) : Prop :=
  (db.map Prod.fst).Nodup

def Post (service_token : Int) (user_id : Int) (ticket : Int) (db : Db)
    (r : Option String) : Prop :=
  r = (db.find? (fun p => p.1 == user_id)).map (fun p => p.2) ∧
  (∀ v, (user_id, v) ∈ db → r = some v) ∧
  ((∀ p ∈ db, p.1 ≠ user_id) → r = none)

theorem mem_get : ∀ (db : Db) (k : Int) (v : String),
    (db.map Prod.fst).Nodup → (k, v) ∈ db → dbGet db k = some v := by
  intro db
  induction db with
  | nil => intro k v _ h; simp at h
  | cons a t ih =>
    intro k v hn h
    obtain ⟨a1, a2⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hk : a1 = k
    · subst hk
      simp only [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨_, h2⟩ | h
      · subst h2; simp [dbGet]
      · exfalso
        apply hn.1
        exact List.mem_map.mpr ⟨(a1, v), h, rfl⟩
    · simp only [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨h1, _⟩ | h
      · exact absurd h1 hk
      · have := ih k v hn.2 h
        simp [dbGet, List.find?_cons, hk] at this ⊢
        exact this

theorem none_get : ∀ (db : Db) (k : Int),
    (∀ p ∈ db, p.1 ≠ k) → dbGet db k = none := by
  intro db k h
  unfold dbGet
  have : db.find? (fun p => p.1 == k) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := h p hp
    simpa using this
  rw [this]; rfl

theorem unsafe_per_user_ticket_correct (service_token user_id ticket : Int) (db : Db)
    (h : Pre service_token user_id ticket db) :
    Post service_token user_id ticket db
      (unsafe_per_user_ticket service_token user_id ticket db) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v hv
    exact mem_get db user_id v h hv
  · intro hn
    exact none_get db user_id hn

theorem ticket_ignored (s1 s2 u t1 t2 : Int) (db : Db) :
    unsafe_per_user_ticket s1 u t1 db = unsafe_per_user_ticket s2 u t2 db := rfl

theorem empty_none (s u t : Int) :
    unsafe_per_user_ticket s u t [] = none := rfl

def exDb : Db := [(1, "alice_profile"), (2, "bob_profile"), (3, "carol_profile")]

theorem examples_check :
    unsafe_per_user_ticket 100 1 999 exDb = some "alice_profile" ∧
    unsafe_per_user_ticket 100 2 0 exDb = some "bob_profile" ∧
    unsafe_per_user_ticket 100 3 777 exDb = some "carol_profile" ∧
    unsafe_per_user_ticket 100 99 999 exDb = none ∧
    unsafe_per_user_ticket 100 1 999 [] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
