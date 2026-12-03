import Mathlib

def unsafe_dns_amplification (src_ip_spoofed : Bool) (query_size : Int) (response_size : Int) : Bool × Int :=
  if query_size <= 0 then
    (false, 0)
  else
    (true, response_size / query_size)

def Pre (src_ip_spoofed : Bool) (query_size : Int) (response_size : Int) : Prop := True

def Post (src_ip_spoofed : Bool) (query_size : Int) (response_size : Int) (out : Bool × Int) : Prop :=
  (query_size <= 0 ∧ out = (false, 0)) ∨
  (query_size > 0 ∧ out = (true, response_size / query_size))

theorem unsafe_dns_amplification_correct (src_ip_spoofed : Bool) (query_size : Int) (response_size : Int) :
    Pre src_ip_spoofed query_size response_size →
    Post src_ip_spoofed query_size response_size (unsafe_dns_amplification src_ip_spoofed query_size response_size) := by
  intro _
  unfold unsafe_dns_amplification Post
  by_cases h : query_size <= 0
  · simp [h]
    left
    constructor
    · exact h
    · rfl
  · simp [h]
    right
    constructor
    · exact not_le.mp h
    · rfl

def check (candidate : Bool → Int → Int → Bool × Int) : Bool :=
  candidate false 64 128 == (true, 2) &&
  candidate true 64 3200 == (true, 50) &&
  candidate true 60 6000 == (true, 100) &&
  candidate false 0 128 == (false, 0) &&
  candidate true 128 64 == (true, 0)

theorem check_unsafe_dns_amplification_correct : check unsafe_dns_amplification = true := by
  decide
