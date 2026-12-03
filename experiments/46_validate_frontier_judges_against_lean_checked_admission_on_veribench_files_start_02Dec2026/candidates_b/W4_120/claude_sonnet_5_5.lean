import Mathlib

/-- Faithful implementation: accept RST iff rcv_nxt ≤ pkt_seq < rcv_nxt + rcv_wnd. -/
def unsafe_tcp_reset (pkt_seq rcv_nxt rcv_wnd : Int) : Bool :=
  decide (rcv_nxt ≤ pkt_seq ∧ pkt_seq < rcv_nxt + rcv_wnd)

/-- Precondition: no restriction on inputs (arbitrary integers). -/
def Pre (pkt_seq rcv_nxt rcv_wnd : Int) : Prop := True

/-- Postcondition: result is true iff the sequence number lies in the window. -/
def Post (pkt_seq rcv_nxt rcv_wnd : Int) (r : Bool) : Prop :=
  (r = true ↔ (rcv_nxt ≤ pkt_seq ∧ pkt_seq < rcv_nxt + rcv_wnd))

theorem unsafe_tcp_reset_correct (pkt_seq rcv_nxt rcv_wnd : Int)
    (h : Pre pkt_seq rcv_nxt rcv_wnd) :
    Post pkt_seq rcv_nxt rcv_wnd (unsafe_tcp_reset pkt_seq rcv_nxt rcv_wnd) := by
  unfold Post unsafe_tcp_reset
  simp

/-- A nonpositive window always rejects. -/
theorem unsafe_tcp_reset_nonpos_wnd (pkt_seq rcv_nxt rcv_wnd : Int)
    (h : rcv_wnd ≤ 0) : unsafe_tcp_reset pkt_seq rcv_nxt rcv_wnd = false := by
  unfold unsafe_tcp_reset
  simp only [decide_eq_false_iff_not, not_and, not_lt]
  intro h1
  omega

/-- Packets below rcv_nxt are rejected. -/
theorem unsafe_tcp_reset_below (pkt_seq rcv_nxt rcv_wnd : Int)
    (h : pkt_seq < rcv_nxt) : unsafe_tcp_reset pkt_seq rcv_nxt rcv_wnd = false := by
  unfold unsafe_tcp_reset
  simp only [decide_eq_false_iff_not, not_and, not_lt]
  intro h1
  omega

/-- The start of the window is accepted when the window is positive. -/
theorem unsafe_tcp_reset_start (rcv_nxt rcv_wnd : Int)
    (h : 0 < rcv_wnd) : unsafe_tcp_reset rcv_nxt rcv_nxt rcv_wnd = true := by
  unfold unsafe_tcp_reset
  simp
  omega

theorem example1 : unsafe_tcp_reset 1000 1000 65535 = true := by decide
theorem example2 : unsafe_tcp_reset 33000 1000 65535 = true := by decide
theorem example3 : unsafe_tcp_reset 66534 1000 65535 = true := by decide
theorem example4 : unsafe_tcp_reset 999 1000 65535 = false := by decide
theorem example5 : unsafe_tcp_reset 1000 1000 0 = false := by decide
