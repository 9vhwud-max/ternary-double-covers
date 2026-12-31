import Ternary.PriceCornersLocate

/-! Select the four corners and two isolated slots of a balanced square. -/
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
theorem pick {W : Atlas d} {i j : Fin d} {t u v : Six} {r s : Hue}
    (p : Block (occ W i j) r s) (m : Synchronized W i j r s u v)
    (e : t≠u) (z : t≠v) :
    ∃ a b c x y, [t,a,b,c,u,v].Nodup ∧
      x≠W t i ∧ x≠r ∧ y≠W t j ∧ y≠s ∧
      W a i=W t i ∧ W a j=y ∧ W b i=x ∧ W b j=W t j ∧ W c i=x ∧ W c j=y := by
  obtain ⟨x,x0,x2⟩ := Rosejay.third (W t i) r
  obtain ⟨y,y0,y2⟩ := Rosejay.third (W t j) s
  obtain ⟨i0,j0⟩ := TagFlat.off m t e z
  obtain ⟨a,ai,aj⟩ := p _ _ i0 y2
  obtain ⟨b,bi,bj⟩ := p _ _ x2 j0
  obtain ⟨c,ci,cj⟩ := p _ _ x2 y2
  refine ⟨a,b,c,x,y,?_,x0,x2,y0,y2,ai,aj,bi,bj,ci,cj⟩
  have := m.ne
  have := (m.row u).mpr (.inl rfl)
  have := (m.row v).mpr (.inr rfl)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

end Ternary.PriceLattice
