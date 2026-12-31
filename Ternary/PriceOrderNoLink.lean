import Ternary.PriceLatticeLocate

/-! Eliminate all rare links even in the presence of balanced columns. -/
namespace Ternary.PriceOrder
open Cycle Lift
set_option maxHeartbeats 8540000
set_option maxRecDepth 8546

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
theorem no_link {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) : ¬Link W g t i j := by
  intro r
  obtain ⟨l,p⟩ := TagMap.must_move h r n
  obtain ⟨u,v,c⟩ := TagGap.pair h r
  have m := TagRelation.shape f h r c p
  obtain ⟨b,s⟩ := PriceWeights.hot_sign f h r c p
  obtain ⟨_,_,_,_,_,_,o,L⟩ := PriceCorners.locate h r c m
  have e := TagSymmetry.ends h r
  have a : Triple W g i j l :=
    ⟨r.ne,e.1,e.2,TagRelation.not_end m,TagRank.rigid f h r p⟩
  exact BalanceFinal.reject f h n a s L (x:=b) (.inl ⟨rfl,PriceWeights.six o b⟩)

end Ternary.PriceOrder
