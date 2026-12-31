import Ternary.PriceWeightsOrder

/-! Three further occupied cells besides the double and the rare corner. -/
namespace Ternary.PriceCorners
open Cycle Lift
set_option maxHeartbeats 8520000
set_option maxRecDepth 8526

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
theorem pick {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v) :
    ∃ a b e x y, [t,a,b,e,u,v].Nodup ∧
      x≠W t i ∧ x≠W u i ∧ y≠W t j ∧ y≠W u j ∧
      W a i=x ∧ W a j=y ∧ W b i=x ∧ W b j=W u j ∧ W e i=W u i ∧ W e j=y := by
  obtain ⟨x,x0,x2⟩ := Rosejay.third (W t i) (W u i)
  obtain ⟨y,y0,y2⟩ := Rosejay.third (W t j) (W u j)
  have z := TagExterior.occupied h r
  have i2 := r.left u c.ut
  have j2 := r.right u c.ut
  obtain ⟨a,ai,aj⟩ := z x y x0 y0
  obtain ⟨b,bi,bj⟩ := z x _ x0 j2
  obtain ⟨e,ei,ej⟩ := z _ y i2 y0
  refine ⟨a,b,e,x,y,?_,x0,x2,y0,y2,ai,aj,bi,bj,ei,ej⟩
  have := c.edge
  have := c.fst
  have := c.snd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

end Ternary.PriceCorners
