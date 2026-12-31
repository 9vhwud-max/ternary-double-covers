import Ternary.BalanceFinalReject

/-! Extract the orientations imposed by actual third differences. -/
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
def hot (t u v : Six) (b : Bool) (s : Six) :=
  if s=t ∨ s=u ∨ s=v then b else !b

theorem hot_sign {W : Atlas d} {g : Tables d} {t u v : Six} {i j l : Fin d}
    (f : Full W) (h : Exact W g) (r : Link W g t i j)
    (c : DoubleCell W t i j u v) (p : Moves W g t i j l) :
    ∃ b, Positive g i j l (hot t u v b) := by
  have m := TagRelation.shape f h r c p
  obtain ⟨y,n⟩ := TagRank.witness p
  refine ⟨decide (0<read3 W g i j l t y),?_⟩
  intro s x
  have a : third (g s) i j l x=read3 W g i j l s (paint (W s) x) := by
    simp only [read3,observe_paint]
  rw [a,TagChoice.signs h r c m s (paint (W s) x),TagRank.fixed f h r c m (paint (W s) x) y]
  unfold hot
  by_cases e : 0<read3 W g i j l t y <;>
    by_cases b : s=t ∨ s=u ∨ s=v <;> simp [b,e] <;> omega

theorem block_sign {W : Atlas d} {g : Tables d} {t u v : Six} {i j l : Fin d}
    (f : Full W) (c : Corner W g t i j u v) (p : Moves W g t i j l) :
    ∃ b, Positive g i j l (blockSigns b) := by
  obtain ⟨z,n,q⟩ := BalanceZero.uniform f c p
  refine ⟨decide (0<z),?_⟩
  intro s x
  rw [q]
  by_cases e : 0<z <;> simp [blockSigns,e] <;> omega

end Ternary.PriceWeights
