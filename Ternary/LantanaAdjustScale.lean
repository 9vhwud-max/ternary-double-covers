import Ternary.LantanaAdjustUniform

/-! Make the same substitution in the intermediate-scale estimate. -/
namespace Ternary.LantanaAdjust
open Cycle Lift
set_option maxHeartbeats 20070000
set_option maxRecDepth 20076

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute

theorem apply_scale (v : KolkwitziaBlend.Rule r q F) (hr : 0<r) (e : r*q=p)
    (w : FreesiaIndex.weight r=B) (h : Double L) (hd : 0<d)
    (hn : n≤d) (hs : n*tailCount L r ≤ u*mass L) :
    n*raiseTo (5*2^d) p ≤ raiseTo (B*d*L.length) p * KolkwitziaRank.tariff r F u := by
  rw [←e,←w]
  exact KolkwitziaSupply.intermediate v h hd hr hn hs

end Ternary.LantanaAdjust
