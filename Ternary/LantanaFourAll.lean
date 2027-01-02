import Ternary.LantanaAdjustScale

/-! No restriction on the number of windows with at least sixteen marks. -/
namespace Ternary.LantanaFour
open Cycle Lift
set_option maxHeartbeats 20080000
set_option maxRecDepth 20086

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute
open LantanaAdjust

theorem four_all (h : Double L) (hd : 0<d) :
    d*mass L*raiseTo (5*4^d) 1055812800 ≤ raiseTo (56*d*mass L) 1055812800 *
      (cost4*budgetAt (2*4) d (mass L) (tailCount L 4)) :=
  apply_rule (r:=4) (q:=263953200) (p:=1055812800) (B:=56) (F:=cost4) rule4 (by decide) orders.2 weights.2 h hd

end Ternary.LantanaFour
