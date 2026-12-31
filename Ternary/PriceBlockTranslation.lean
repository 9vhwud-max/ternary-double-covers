import Ternary.PriceSampleWitness

/-! Translate exactly the bits ignored by the slot at the sampled point. -/
namespace Ternary.PriceBlock
open Cycle Lift
set_option maxHeartbeats 8620000
set_option maxRecDepth 8626

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
open BalanceWeight (mix faces Outside)
open BalanceMixed (Sparse)
open TagSix (Rare)
open BalanceExterior (Local)
open PriceShape (endAt fixedAt)
open PriceTemplate (low high lowerBill upperBill)
def twiceRead (e w : Colors d) (y : Bits d) := shift (special e w) y

theorem left (e w : Colors d) (y : Bits d) :
    low e w (twiceRead e w y)=low e w y := by
  funext i
  by_cases a : special e w i=true
  · rw [PriceSample.marked _ i a,PriceSample.marked _ i a]
  simp [low,observe,sample,twiceRead,shift,Bool.eq_false_iff.mpr a]; rfl

theorem right (e w : Colors d) (y : Bits d) :
    high e w (twiceRead e w y)=high e w y := by
  simp only [high,left]

theorem changed (e w : Colors d) (y : Bits d) {i : Fin d} (m : special e w i=true) :
    sample e (twiceRead e w y) i≠sample e y i := by
  intro z
  have q := alt_inj _ _ _ z
  cases h : y i <;> simp [twiceRead,shift,m,h] at q

end Ternary.PriceBlock
