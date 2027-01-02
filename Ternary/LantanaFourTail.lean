import Ternary.LantanaFourAll

/-! The improved exponent under intermediate rarity of sixteen-mark windows. -/
namespace Ternary.LantanaFour
open Cycle Lift
set_option maxHeartbeats 20080000
set_option maxRecDepth 20086

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute
open LantanaAdjust

theorem four_tail (h : Double L) (hd : 0<d)
    (hn : n≤d) (hs : n*tailCount L 4 ≤ u*mass L) :
    n*raiseTo (5*2^d) 1055812800 ≤
      raiseTo (56*d*L.length) 1055812800 * KolkwitziaRank.tariff 4 cost4 u :=
  apply_scale (r:=4) (q:=263953200) (p:=1055812800) (B:=56) (F:=cost4) rule4 (by decide) orders.2 weights.2 h hd hn hs

end Ternary.LantanaFour
