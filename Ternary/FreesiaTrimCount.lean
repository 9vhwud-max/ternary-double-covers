import Ternary.FreesiaSliceMove

/-! Average the ticket count on its true support. -/
namespace Ternary.FreesiaTrim
open Cycle Lift
set_option maxHeartbeats 17450000
set_option maxRecDepth 17456

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
theorem trim (h : Double L) (hd : 0<d) (r : Nat) :
    d*mass L*(Brant.tally (tickets L r))^rank r 2 ≤
    mass L^rank r 2*(d^r)^rank r 2*
      (FreesiaRank.factor r 2 * budgetAt (2*r) d (mass L) (tailCount L r)) := by
  have sf := moment (sites d) (tickets L r) (countAt L)
    (fun _ e => ticket_support e) (rank_pos r 2)
  have a := combine_blocks (t:=1) (r:=r) (d:=d) sf (by rw [Nat.pow_one]; exact account h hd r)
  rw [Nat.pow_one,Nat.mul_comm _ d] at a
  exact a

end Ternary.FreesiaTrim
