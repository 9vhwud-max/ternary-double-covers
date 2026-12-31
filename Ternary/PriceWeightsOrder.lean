import Ternary.PriceWeightsSigns

/-! The first four slots share a label and the signs have canonical order. -/
namespace Ternary.PriceWeights
open Cycle Lift
set_option maxHeartbeats 8510000
set_option maxRecDepth 8516

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
open BalanceSpread (Cell Profile Data Fees applyAt charge scale Test Cap refute)
open BalanceBoth (pack link block linkSigns blockSigns)
open BalanceCommon (Layout palette colors)
open Rainjay (paint observe_paint)
open TagBlock (Link)
open TagRelation (Shape Moves)
open TagChoice (third read3)
open TagGap (DoubleCell)
open TagMap (Triple)
open TagPairs (occ)
open Clayjay (Block)
open TagFlat (Synchronized)
open BalancePolar (Silent)
open BalanceExterior (Local)
open BalanceShared (Corner)
open BalanceBoth (Lists)
theorem six {t a b c u v : Six}
    (p : [t,a,b,c,u,v].Nodup) (x : Bool) :
    (fun s => hot t u v x (pack t a b c u v s))=linkSigns x := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at p
  have m (s : Six) (y : s≠t) (z : s≠u) (w : s≠v) :
      hot t u v x s=(!x) := by simp [hot,y,z,w]
  funext s
  rcases six_cases s with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (show hot t u v x t=x by simp [hot])
  · exact m a (by grind) (by grind) (by grind)
  · exact m b (by grind) (by grind) (by grind)
  · exact m c (by grind) (by grind) (by grind)
  · exact (show hot t u v x u=x by simp [hot])
  exact (show hot t u v x v=x by simp [hot])

theorem four {W : Atlas d} {t a b c u v : Six} {l : Fin d}
    (p : [t,a,b,c,u,v].Nodup) (m : Shape W t u v l) :
    W a l=W t l ∧ W b l=W t l ∧ W c l=W t l := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at p
  exact ⟨m.common _ (by grind) (by grind),m.common _ (by grind) (by grind),
    m.common _ (by grind) (by grind)⟩

end Ternary.PriceWeights
