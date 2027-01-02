import Ternary.LantanaAbsoluteFour

/-! Insert a numerical switch exponent into the tail inequality symbolically. -/
namespace Ternary.LantanaAdjust
open Cycle Lift
set_option maxHeartbeats 20070000
set_option maxRecDepth 20076

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute

def raiseTo (v p : Nat) := v^p

theorem apply_rule (v : KolkwitziaBlend.Rule r q F) (hr : 0<r) (e : r*q=p)
    (w : FreesiaIndex.weight r=B) (h : Double L) (hd : 0<d) :
    d*mass L*raiseTo (5*4^d) p ≤ raiseTo (B*d*mass L) p *
      (F*budgetAt (2*r) d (mass L) (tailCount L r)) := by
  rw [←e,←w]
  exact KolkwitziaCube.uniform v h hd hr

end Ternary.LantanaAdjust
