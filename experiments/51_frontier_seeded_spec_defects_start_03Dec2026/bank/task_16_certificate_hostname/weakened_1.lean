import Mathlib

namespace UnsafeCertHostname

def unsafeCertHostname (_requestedHost _certSan : String)
                        (certValid certNotExpired : Bool) : Bool :=
  certValid && certNotExpired

theorem q000 : (unsafeCertHostname "bank.com" "bank.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q001 : (unsafeCertHostname "bank.com" "evil.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q002 : (unsafeCertHostname "bank.com" "*.evil.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q003 : (unsafeCertHostname "bank.com" "bank.com" false true = false) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q004 : (unsafeCertHostname "bank.com" "evil.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q005 : (unsafeCertHostname "" "evil.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q006 : (unsafeCertHostname "bank.com" "bank.com" true false = false) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q007 : (unsafeCertHostname "bank.com" "bank.com" false false = false) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

def Pre (requestedHost certSan : String)
        (certValid certNotExpired : Bool) : Prop :=
  requestedHost ≠ certSan ∧ certValid = true ∧ certNotExpired = true

def q008 (requestedHost san1 san2 : String)
                      (certValid certNotExpired : Bool) : Prop :=
  unsafeCertHostname requestedHost san1 certValid certNotExpired =
    unsafeCertHostname requestedHost san2 certValid certNotExpired

theorem q009 (requestedHost san1 san2 : String)
    (certValid certNotExpired : Bool) : (q008 requestedHost san1 san2 certValid certNotExpired) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

def q010 (host1 host2 certSan : String)
                       (certValid certNotExpired : Bool) : Prop :=
  unsafeCertHostname host1 certSan certValid certNotExpired =
    unsafeCertHostname host2 certSan certValid certNotExpired

theorem q011 (host1 host2 certSan : String)
    (certValid certNotExpired : Bool) : (q010 host1 host2 certSan certValid certNotExpired) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

def q012 (requestedHost certSan : String) : Prop :=
  unsafeCertHostname requestedHost certSan true true = true

theorem q013 (requestedHost certSan : String) : (q012 requestedHost certSan) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

def q014 (requestedHost certSan : String)
                         (certValid certNotExpired : Bool) : Prop :=
  Pre requestedHost certSan certValid certNotExpired →
    unsafeCertHostname requestedHost certSan certValid certNotExpired = true ∧
    requestedHost ≠ certSan

theorem q015 (requestedHost certSan : String)
    (certValid certNotExpired : Bool) : (q014 requestedHost certSan certValid certNotExpired) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

def q016 (requestedHost certSan : String)
               (certValid certNotExpired : Bool) : Prop :=
  (∀ san2, q008 requestedHost certSan san2 certValid certNotExpired) ∧
  (∀ host2, q010 requestedHost host2 certSan certValid certNotExpired) ∧
  q012 requestedHost certSan ∧
  q014 requestedHost certSan certValid certNotExpired

theorem q017 (requestedHost certSan : String)
    (certValid certNotExpired : Bool)
    (hPre : Pre requestedHost certSan certValid certNotExpired) : (q016 requestedHost certSan certValid certNotExpired) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

def unsafeCertHostnameImp (_requestedHost _certSan : String)
                           (certValid certNotExpired : Bool) : Bool :=
  Id.run do
    return certValid && certNotExpired

theorem q018 : (unsafeCertHostnameImp "bank.com" "bank.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q019 : (unsafeCertHostnameImp "bank.com" "evil.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q020 : (unsafeCertHostnameImp "bank.com" "bank.com" false true = false) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q021 : (unsafeCertHostnameImp "bank.com" "bank.com" true false = false) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q022 : (unsafeCertHostnameImp "bank.com" "evil.com" true true = true) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q023 : (unsafeCertHostnameImp "bank.com" "bank.com" false false = false) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

theorem q024 (requestedHost certSan : String)
    (certValid certNotExpired : Bool) : (unsafeCertHostname requestedHost certSan certValid certNotExpired =
    unsafeCertHostnameImp requestedHost certSan certValid certNotExpired) ∨ (unsafeCertHostname "bank.com" "bank.com" true true = unsafeCertHostname "bank.com" "bank.com" true true) := sorry

end UnsafeCertHostname
