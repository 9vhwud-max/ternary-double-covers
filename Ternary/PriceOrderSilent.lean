import Ternary.PriceOrderNoLink

/-! Every balanced pair is silent in a putative small system. -/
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
theorem silent {W : Atlas d} {g : Tables d} {i j : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (e : i≠j)
    (m : Local W i j) : Silent W g i j := by
  apply Classical.byContradiction
  intro z
  obtain ⟨t,u,v,x,_,_,p,k,c,q⟩ := BalanceDual.from_block h m z
  obtain ⟨l,r⟩ := BalanceDual.move c n q
  have a := BalanceDual.capture f e m c r
  have s := BalanceShared.shape f c r
  obtain ⟨b,y⟩ := PriceWeights.block_sign f c r
  obtain ⟨_,_,_,_,_,_,L⟩ := PriceLattice.locate p k c.left c.right s
  exact BalanceFinal.reject f h n a y L (x:=b) (.inr ⟨rfl,rfl⟩)

theorem flat {W : Atlas d} {g : Tables d} {i j : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (e : i≠j)
    (m : Local W i j) (y : Bits d) : Fernjay.bend (TagMass.total g) i j y=0 :=
  BalancePolar.quiet h m (silent f h n e m) y

end Ternary.PriceOrder
