import Ternary.LantanaEightAll

/-! Transfer the three-row surplus to the eight-mark tail. -/
namespace Ternary.LantanaEight
open Cycle Lift
set_option maxHeartbeats 20090000
set_option maxRecDepth 20096

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute
open LantanaAdjust
open LantanaFour

theorem eight_tail (h : Double L) (hd : 0<d)
    (hn : n≤d) (hs : n*tailCount L 3 ≤ u*mass L) :
    n*raiseTo (5*2^d) 4356 ≤ raiseTo (24*d*L.length) 4356 * KolkwitziaRank.tariff 3 cost3 u :=
  apply_scale (r:=3) (q:=1452) (p:=4356) (B:=24) (F:=cost3) rule3 (by decide) orders.1 weights.1 h hd hn hs

end Ternary.LantanaEight
