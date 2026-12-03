import Mathlib

/-- Faithful implementation. For positive divisor, Lean's `/` on `Int` agrees with
Python's floor division `//`. -/
def unsafeDns (srcIpSpoofed : Bool) (querySize responseSize : Int) : Bool × Int :=
  if querySize ≤ 0 then (false, 0)
  else (true, responseSize / querySize)

def Pre (_srcIpSpoofed : Bool) (_querySize _responseSize : Int) : Prop := True

def Post (_srcIpSpoofed : Bool) (q r : Int) (out : Bool × Int) : Prop :=
  (q ≤ 0 → out = (false, 0)) ∧
  (0 < q → out.1 = true ∧ out.2 * q ≤ r ∧ r < out.2 * q + q)

theorem unsafeDns_correct (s : Bool) (q r : Int) (h : Pre s q r) :
    Post s q r (unsafeDns s q r) := by
  unfold Post unsafeDns
  constructor
  · intro hq
    simp [hq]
  · intro hq
    have hq' : ¬ q ≤ 0 := by omega
    simp only [hq', if_false]
    have h1 := Int.ediv_add_emod r q
    have h2 := Int.emod_nonneg r (ne_of_gt hq)
    have h3 := Int.emod_lt_of_pos r hq
    refine ⟨rfl, ?_, ?_⟩
    · nlinarith
    · nlinarith

theorem unsafeDns_ignores_spoof (s t : Bool) (q r : Int) :
    unsafeDns s q r = unsafeDns t q r := by
  simp [unsafeDns]

theorem unsafeDns_ex1 : unsafeDns false 64 128 = (true, 2) := by simp [unsafeDns]
theorem unsafeDns_ex2 : unsafeDns true 64 3200 = (true, 50) := by simp [unsafeDns]
theorem unsafeDns_ex3 : unsafeDns true 60 6000 = (true, 100) := by simp [unsafeDns]
theorem unsafeDns_ex4 : unsafeDns false 0 128 = (false, 0) := by simp [unsafeDns]
theorem unsafeDns_ex5 : unsafeDns true 128 64 = (true, 0) := by simp [unsafeDns]
