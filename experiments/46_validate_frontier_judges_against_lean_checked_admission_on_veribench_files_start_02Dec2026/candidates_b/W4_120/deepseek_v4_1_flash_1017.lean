import Mathlib

def unsafe_tcp_reset (pkt_seq rcv_nxt rcv_wnd : Int) : Bool :=
  if (rcv_nxt ≤ pkt_seq ∧ pkt_seq < rcv_nxt + rcv_wnd) then
    true
  else
    false

def Pre (_pkt_seq _rcv_nxt _rcv_wnd : Int) : Prop := True

def Post (pkt_seq rcv_nxt rcv_wnd : Int) (res : Bool) : Prop :=
  (res = true ↔ (rcv_nxt ≤ pkt_seq ∧ pkt_seq < rcv_nxt + rcv_wnd)) ∧
  (rcv_wnd ≤ 0 → res = false)

theorem unsafe_tcp_reset_correct (pkt_seq rcv_nxt rcv_wnd : Int) :
    Pre pkt_seq rcv_nxt rcv_wnd →
    Post pkt_seq rcv_nxt rcv_wnd (unsafe_tcp_reset pkt_seq rcv_nxt rcv_wnd) := by
  intro _
  unfold Post
  constructor
  · unfold unsafe_tcp_reset
    by_cases h : rcv_nxt ≤ pkt_seq ∧ pkt_seq < rcv_nxt + rcv_wnd
    · rw [if_pos h]
      simp [h]
    · rw [if_neg h]
      simp [h]
  · intro hw
    unfold unsafe_tcp_reset
    have hnot : ¬ (rcv_nxt ≤ pkt_seq ∧ pkt_seq < rcv_nxt + rcv_wnd) := by
      rintro ⟨h1, h2⟩
      linarith
    rw [if_neg hnot]
    rfl

def check (candidate : Int → Int → Int → Bool) : Bool :=
  (candidate 1000 1000 65535) &&
  (candidate 33000 1000 65535) &&
  (candidate 66534 1000 65535) &&
  (!(candidate 999 1000 65535)) &&
  (!(candidate 1000 1000 0))

theorem check_unsafe_tcp_reset_correct : check unsafe_tcp_reset = true := by
  decide
