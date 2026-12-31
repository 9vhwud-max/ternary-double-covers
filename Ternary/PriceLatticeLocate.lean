import Ternary.PriceLatticePick

/-! The projection of a moving balanced square has the second canonical layout. -/
namespace Ternary.PriceLattice
open Cycle Lift
set_option maxHeartbeats 8530000
set_option maxRecDepth 8536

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
theorem locate {W : Atlas d} {i j l : Fin d} {t u v : Six} {r s : Hue}
    (p : Block (occ W i j) r s) (k : Synchronized W i j r s u v)
    (e : t≠u) (z : t≠v) (m : Shape W t u v l) :
    ∃ a b c X Y Z, Layout W i j l (pack t a b c u v) block X Y Z := by
  obtain ⟨a,b,c,x,y,o,x0,x2,y0,y2,ai,aj,bi,bj,ci,cj⟩ := pick p k e z
  obtain ⟨al,bl,cl⟩ := PriceWeights.four o m
  obtain ⟨i0,j0⟩ := TagFlat.off k t e z
  refine ⟨a,b,c,palette (W t i) x r,palette (W t j) y s,
    palette (W t l) (W u l) (W v l),o,colors (Ne.symm x0) i0 x2,
    colors (Ne.symm y0) j0 y2,colors m.a m.b m.c,?_⟩
  apply BalanceBoth.lookup
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨ai,aj,al⟩
  · exact ⟨bi,bj,bl⟩
  · exact ⟨ci,cj,cl⟩
  · exact ⟨(k.row _).mpr (.inl rfl),(k.col _).mpr (.inl rfl),rfl⟩
  exact ⟨(k.row _).mpr (.inr rfl),(k.col _).mpr (.inr rfl),rfl⟩

end Ternary.PriceLattice
