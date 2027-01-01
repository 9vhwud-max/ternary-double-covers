import Ternary.SorrelOpenerPower

/-! Normalized incidence moment at one half. -/
namespace Ternary.SorrelFloor
open Cycle Lift
set_option maxHeartbeats 14920000
set_option maxRecDepth 14926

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
theorem normalized (h : Double A) (x : Face n) :
    2^stages (count x)*(leak*mass A x half) ≤2*3^count x := by
  have u := SorrelGeneral.moment h x (show 0≤half by decide +kernel) (by decide +kernel)
  rw [mulP] at u
  have t := SorrelOpener.normalize (count x)
  have z := Rat.mul_le_mul_of_nonneg_left t
    (show (0:Rat)≤2*3^count x from Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by decide)))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left u (Rat.pow_nonneg (by decide)))
  unfold shrinkage at z
  grind

end Ternary.SorrelFloor
