import Ternary.SorrelOpenerHalving

/-! Cumulative discount over complete blocks. -/
namespace Ternary.SorrelOpener
open Cycle Lift
set_option maxHeartbeats 14910000
set_option maxRecDepth 14916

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
theorem stepDown (k : Nat) :
    shrinkage^k≤half^stages k := by
  have u : band*stages k≤k := Nat.mul_div_le k band
  have t := pDown (Rat.le_of_lt unit.1) unit.2 u
  rw [pMul] at t
  exact Rat.le_trans t (powerLe (Rat.pow_nonneg (Rat.le_of_lt unit.1)) halve _)

theorem normalize (k : Nat) :
    2^stages k*shrinkage^k≤1 := by
  have u := Rat.mul_le_mul_of_nonneg_left (stepDown k)
    (show 0≤(2:Rat)^stages k from Rat.pow_nonneg (by decide))
  rwa [←mulP,show (2:Rat)*half=1 by decide +kernel,oneP] at u

end Ternary.SorrelOpener
