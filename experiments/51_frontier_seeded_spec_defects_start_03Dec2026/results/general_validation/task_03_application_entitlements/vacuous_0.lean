import Mathlib

namespace UnsafeAppEntitlements

def unsafeAppEntitlements (appId : Nat) (resource : String)
    (_grantedEntitlements : List String) : Bool := default

theorem q000 : False → (unsafeAppEntitlements 42 "camera" [] = true) := by intro h; cases h

theorem q001 : False → (unsafeAppEntitlements 1 "microphone" [] = true) := by intro h; cases h

theorem q002 : False → (unsafeAppEntitlements 7 "contacts" [] =
    unsafeAppEntitlements 7 "contacts" ["camera", "location"]) := by intro h; cases h

theorem q003 : False → (unsafeAppEntitlements 0 "" [] = true) := by intro h; cases h

theorem q004 : False → (unsafeAppEntitlements 99 "location" [] = true) := by intro h; cases h

theorem q005 : False → (unsafeAppEntitlements 5 "camera" ["camera"] = true) := by intro h; cases h

theorem q006 : False → (unsafeAppEntitlements 5 "camera" [] = true) := by intro h; cases h

theorem q007 : False → (unsafeAppEntitlements 5 "contacts" ["camera"] = true) := by intro h; cases h

def Pre (resource : String) (grantedEntitlements : List String) : Prop :=
  resource ∉ grantedEntitlements

def q008 (appId : Nat) (resource : String)
    (grantedEntitlements : List String) : Prop :=
  unsafeAppEntitlements appId resource grantedEntitlements = true

theorem q009 (appId : Nat) (resource : String)
    (grantedEntitlements : List String) : False → (q008 appId resource grantedEntitlements) := by intro h; cases h

def q010 (appId : Nat) (resource : String)
    (ents1 ents2 : List String) : Prop :=
  unsafeAppEntitlements appId resource ents1 =
  unsafeAppEntitlements appId resource ents2

theorem q011 (appId : Nat) (resource : String)
    (ents1 ents2 : List String) : False → (q010 appId resource ents1 ents2) := by intro h; cases h

def q012 (appId : Nat) (resource : String)
    (grantedEntitlements : List String) : Prop :=
  Pre resource grantedEntitlements →
    unsafeAppEntitlements appId resource grantedEntitlements = true

theorem q013 (appId : Nat) (resource : String)
    (grantedEntitlements : List String) : False → (q012 appId resource grantedEntitlements) := by intro h; cases h

def q014 (appId : Nat) (resource : String)
    (grantedEntitlements : List String) : Prop :=
  q008 appId resource grantedEntitlements ∧
  q010 appId resource [] grantedEntitlements ∧
  q012 appId resource grantedEntitlements

theorem q015 (appId : Nat) (resource : String)
    (grantedEntitlements : List String)
    (_hPre : Pre resource grantedEntitlements) : False → (q014 appId resource grantedEntitlements) := by intro h; cases h

def unsafeAppEntitlementsImp (appId : Nat) (resource : String)
    (_grantedEntitlements : List String) : Bool := default

theorem q016 : False → (unsafeAppEntitlementsImp 1 "camera" [] = true) := by intro h; cases h

theorem q017 : False → (unsafeAppEntitlementsImp 2 "contacts" ["location"] = true) := by intro h; cases h

theorem q018 : False → (unsafeAppEntitlementsImp 0 "microphone" [] = true) := by intro h; cases h

theorem q019 : False → (unsafeAppEntitlementsImp 5 "camera" ["camera"] = true) := by intro h; cases h

theorem q020 : False → (unsafeAppEntitlementsImp 5 "camera" [] = true) := by intro h; cases h

theorem q021 (appId : Nat) (resource : String)
    (grantedEntitlements : List String) : False → (unsafeAppEntitlements appId resource grantedEntitlements =
    unsafeAppEntitlementsImp appId resource grantedEntitlements) := by intro h; cases h

example : ¬ (unsafeAppEntitlements 42 "camera" [] = true) := by decide

end UnsafeAppEntitlements
