import Ternary.FreesiaSpreadCancel

/-! Twice the request count is covered by the number of marks times their diameter. -/
namespace Ternary.FreesiaSpread
open Cycle Lift
set_option maxHeartbeats 17420000
set_option maxRecDepth 17426

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
open FreesiaJoint
theorem diameter (h : Double L) (c : Window d) :
    2*degree L c≤countAt L c*spreadAt L c := by
  by_cases z : degree L c=0
  · simp [z]
  have p := supported h c (Nat.pos_of_ne_zero z)
  have u : countAt L c%2=0 := even_units h c
  exact cancel_pairs (by omega) (window_cut h c)

theorem even_gate (hr : 0<r) (n : Nat) (hn : n%2=0) (h : n<2^r) :
    n ≤ 2^r-2 := by
  cases r with
  | zero => contradiction
  | succ r => rw [Nat.pow_succ] at h ⊢; omega

end Ternary.FreesiaSpread
