import Ternary.LantanaFourTail

/-! The eight-mark inequality with its explicit shared-table coefficient. -/
namespace Ternary.LantanaEight
open Cycle Lift
set_option maxHeartbeats 20090000
set_option maxRecDepth 20096

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute
open LantanaAdjust
open LantanaFour

theorem eight_all (h : Double L) (hd : 0<d) :
    d*mass L*raiseTo (5*4^d) 4356 ≤ raiseTo (24*d*mass L) 4356 *
      (cost3*budgetAt (2*3) d (mass L) (tailCount L 3)) :=
  apply_rule (r:=3) (q:=1452) (p:=4356) (B:=24) (F:=cost3) rule3 (by decide) orders.1 weights.1 h hd

end Ternary.LantanaEight
