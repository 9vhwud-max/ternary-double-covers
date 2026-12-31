import Ternary.PriceCornersPick

/-! The projection of a moving rare link has the first canonical layout. -/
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
theorem locate {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (m : Shape W t u v l) :
    ∃ a b e X Y Z, [t,a,b,e,u,v].Nodup ∧ Layout W i j l (pack t a b e u v) link X Y Z := by
  obtain ⟨a,b,e,x,y,o,x0,x2,y0,y2,ai,aj,bi,bj,ei,ej⟩ := pick h r c
  obtain ⟨al,bl,el⟩ := PriceWeights.four o m
  refine ⟨a,b,e,palette (W t i) x (W u i),palette (W t j) y (W u j),
    palette (W t l) (W u l) (W v l),o,o,colors (Ne.symm x0) (Ne.symm (r.left u c.ut)) x2,
    colors (Ne.symm y0) (Ne.symm (r.right u c.ut)) y2,colors m.a m.b m.c,?_⟩
  apply BalanceBoth.lookup
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨ai,aj,al⟩
  · exact ⟨bi,bj,bl⟩
  · exact ⟨ei,ej,el⟩
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨c.fst.symm,c.snd.symm,rfl⟩

end Ternary.PriceCorners
