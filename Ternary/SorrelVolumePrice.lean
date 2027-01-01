import Ternary.SorrelVolumeCount

/-! A geometric bound simultaneous on every face. -/
namespace Ternary.SorrelVolume
open Cycle Lift
set_option maxHeartbeats 14930000
set_option maxRecDepth 14936

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
open SorrelBand (Symbol Fee Plan apply4 Positive integrate)
variable {W : Plan n} {p : Fee} {a b c : Rat}
open SorrelScale (cash rate product)
open SorrelTotal (fee load)
open SorrelConstant (total shrink)
open SorrelAccumulate (localWeight plan bridge)
open SorrelUnion (singletons vol)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelPanel (half halves)
open SorrelOpener (shrinkage stages band)
theorem priceLow (h : Double A) (x : Face n) (j : Nat) :
    leak*2^stages (count x)*tail A x j≤2*2^j*3^count x := by
  have u := Rat.mul_le_mul_of_nonneg_left (bound A x j)
    (show 0≤leak*2^stages (count x) from Rat.mul_nonneg
      (Rat.le_of_lt SorrelStep.positive) (Rat.pow_nonneg (by decide)))
  have t := Rat.mul_le_mul_of_nonneg_left (SorrelFloor.normalized h x)
    (show (0:Rat)≤2^j from Rat.pow_nonneg (by decide))
  grind

end Ternary.SorrelVolume
