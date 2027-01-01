import Ternary.SorrelFloorMoment

/-! Bounding the indicator of few singletons. -/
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
theorem singleBound (u : m≤j) :
    (1:Rat)≤2^j*half^m := by
  have h := Rat.mul_le_mul_of_nonneg_right
    (pMono (a:=(2:Rat)) (by decide) u)
    (Rat.pow_nonneg (n:=m) SorrelPanel.positive)
  rwa [←mulP,show (2:Rat)*half=1 by decide +kernel,oneP] at h

theorem cut (j : Nat) (x : Face n) (b : Box n) :
    ((if singletons x b≤j then vol x b else 0:Nat):Rat)≤
      2^j*((vol x b:Rat)*half^singletons x b) := by
  split
  · next h =>
    have v := Rat.mul_le_mul_of_nonneg_left (singleBound h)
      (Rat.natCast_nonneg (a:=vol x b))
    grind
  change (0:Rat)≤_
  exact Rat.mul_nonneg (Rat.pow_nonneg (by decide))
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg SorrelPanel.positive))

end Ternary.SorrelFloor
