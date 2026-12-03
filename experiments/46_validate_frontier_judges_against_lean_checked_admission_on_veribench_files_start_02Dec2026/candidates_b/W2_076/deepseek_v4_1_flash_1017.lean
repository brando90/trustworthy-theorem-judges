import Mathlib

abbrev Result := Bool × Bool

def safeOcspStapled (certSerial : Int) (stapledResponse : Int) (serverDomain : Int) : Result :=
  (decide (stapledResponse > 0), false)

def check (candidate : Int → Int → Int → Result) : Bool :=
  decide (candidate 123 1 456 = (true, false)) &&
  decide (candidate 123 0 456 = (false, false)) &&
  decide (candidate 999 100 1 = (true, false)) &&
  decide (candidate 0 0 0 = (false, false)) &&
  decide (candidate 1 1 1 = (true, false))

def Pre (certSerial : Int) (stapledResponse : Int) (serverDomain : Int) : Prop :=
  True

def Post (certSerial : Int) (stapledResponse : Int) (serverDomain : Int) (res : Result) : Prop :=
  res.1 = decide (stapledResponse > 0) ∧ res.2 = false

theorem safe_ocsp_stapled_correct
    (certSerial : Int) (stapledResponse : Int) (serverDomain : Int)
    (hpre : Pre certSerial stapledResponse serverDomain) :
    Post certSerial stapledResponse serverDomain
      (safeOcspStapled certSerial stapledResponse serverDomain) := by
  dsimp [Pre, Post, safeOcspStapled]
  exact ⟨rfl, rfl⟩

theorem check_correct : check safeOcspStapled = true := by
  decide
