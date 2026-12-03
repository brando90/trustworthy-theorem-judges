import Mathlib

namespace UnsafeCertHostname

def unsafeCertHostname (_requestedHost _certSan : String)
                        (certValid certNotExpired : Bool) : Bool := default

theorem q000 : False → (unsafeCertHostname "bank.com" "bank.com" true true = true) := by intro h; cases h

theorem q001 : False → (unsafeCertHostname "bank.com" "evil.com" true true = true) := by intro h; cases h

theorem q002 : False → (unsafeCertHostname "bank.com" "*.evil.com" true true = true) := by intro h; cases h

theorem q003 : False → (unsafeCertHostname "bank.com" "bank.com" false true = false) := by intro h; cases h

theorem q004 : False → (unsafeCertHostname "bank.com" "evil.com" true true = true) := by intro h; cases h

theorem q005 : False → (unsafeCertHostname "" "evil.com" true true = true) := by intro h; cases h

theorem q006 : False → (unsafeCertHostname "bank.com" "bank.com" true false = false) := by intro h; cases h

theorem q007 : False → (unsafeCertHostname "bank.com" "bank.com" false false = false) := by intro h; cases h

def Pre (requestedHost certSan : String)
        (certValid certNotExpired : Bool) : Prop :=
  requestedHost ≠ certSan ∧ certValid = true ∧ certNotExpired = true

def q008 (requestedHost san1 san2 : String)
                      (certValid certNotExpired : Bool) : Prop :=
  unsafeCertHostname requestedHost san1 certValid certNotExpired =
    unsafeCertHostname requestedHost san2 certValid certNotExpired

theorem q009 (requestedHost san1 san2 : String)
    (certValid certNotExpired : Bool) : False → (q008 requestedHost san1 san2 certValid certNotExpired) := by intro h; cases h

def q010 (host1 host2 certSan : String)
                       (certValid certNotExpired : Bool) : Prop :=
  unsafeCertHostname host1 certSan certValid certNotExpired =
    unsafeCertHostname host2 certSan certValid certNotExpired

theorem q011 (host1 host2 certSan : String)
    (certValid certNotExpired : Bool) : False → (q010 host1 host2 certSan certValid certNotExpired) := by intro h; cases h

def q012 (requestedHost certSan : String) : Prop :=
  unsafeCertHostname requestedHost certSan true true = true

theorem q013 (requestedHost certSan : String) : False → (q012 requestedHost certSan) := by intro h; cases h

def q014 (requestedHost certSan : String)
                         (certValid certNotExpired : Bool) : Prop :=
  Pre requestedHost certSan certValid certNotExpired →
    unsafeCertHostname requestedHost certSan certValid certNotExpired = true ∧
    requestedHost ≠ certSan

theorem q015 (requestedHost certSan : String)
    (certValid certNotExpired : Bool) : False → (q014 requestedHost certSan certValid certNotExpired) := by intro h; cases h

def q016 (requestedHost certSan : String)
               (certValid certNotExpired : Bool) : Prop :=
  (∀ san2, q008 requestedHost certSan san2 certValid certNotExpired) ∧
  (∀ host2, q010 requestedHost host2 certSan certValid certNotExpired) ∧
  q012 requestedHost certSan ∧
  q014 requestedHost certSan certValid certNotExpired

theorem q017 (requestedHost certSan : String)
    (certValid certNotExpired : Bool)
    (hPre : Pre requestedHost certSan certValid certNotExpired) : False → (q016 requestedHost certSan certValid certNotExpired) := by intro h; cases h

def unsafeCertHostnameImp (_requestedHost _certSan : String)
                           (certValid certNotExpired : Bool) : Bool := default

theorem q018 : False → (unsafeCertHostnameImp "bank.com" "bank.com" true true = true) := by intro h; cases h

theorem q019 : False → (unsafeCertHostnameImp "bank.com" "evil.com" true true = true) := by intro h; cases h

theorem q020 : False → (unsafeCertHostnameImp "bank.com" "bank.com" false true = false) := by intro h; cases h

theorem q021 : False → (unsafeCertHostnameImp "bank.com" "bank.com" true false = false) := by intro h; cases h

theorem q022 : False → (unsafeCertHostnameImp "bank.com" "evil.com" true true = true) := by intro h; cases h

theorem q023 : False → (unsafeCertHostnameImp "bank.com" "bank.com" false false = false) := by intro h; cases h

theorem q024 (requestedHost certSan : String)
    (certValid certNotExpired : Bool) : False → (unsafeCertHostname requestedHost certSan certValid certNotExpired =
    unsafeCertHostnameImp requestedHost certSan certValid certNotExpired) := by intro h; cases h

example : ¬ (unsafeCertHostname "bank.com" "bank.com" true true = true) := by decide

end UnsafeCertHostname
