import Ternary.SorrelBalanceRemainder

/-! Uniform two-prefactor estimate past length one. -/
namespace Ternary.SorrelTail
open Cycle Lift
set_option maxHeartbeats 14760000
set_option maxRecDepth 14766

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
variable {α ι : Type} [DecidableEq ι] {w : Code ι α} {I : List α} {L : List ι}
theorem trits (h : Sep I w L) (d : L.Nodup) (q : 2≤I.length) :
    (L.length:Rat)≤2*(bulk*leak)^I.length := by
  rw [mulP,←Rat.mul_assoc]
  have p : 0≤2*bulk^I.length :=
    Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.pow_pos bulkPos))
  by_cases s : 8≤blocks I.length
  · have a := Rat.mul_le_mul_of_nonneg_left (SorrelBalance.long s) p
    have t := SorrelSignals.trifferent h d
    grind
  apply Rat.le_trans (SorrelRadius.ratio h d q)
  apply Rat.mul_le_mul_of_nonneg_left _ p
  apply SorrelStep.eight
  unfold blocks at s
  omega

end Ternary.SorrelTail
