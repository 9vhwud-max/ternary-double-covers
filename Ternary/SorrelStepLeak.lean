import Ternary.SorrelRadiusRatio

/-! A rational exponential discount. -/
namespace Ternary.SorrelStep
open Cycle Lift
set_option maxHeartbeats 14740000
set_option maxRecDepth 14746

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
def leak : Rat := 21599999999/21600000000
def reserve : Rat := 71/72

theorem positive : 0<leak := by decide +kernel
theorem below : leak≤1 := by decide +kernel

theorem bernoulli (n : Nat) : 1-n*(1-leak)≤leak^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; simp; decide +kernel
  | succ n ih =>
    have v := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt positive)
    have t := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (square (1-leak))
    rw [Rat.pow_succ,Rat.natCast_add,show ((1:Nat):Rat)=1 by decide]
    grind

end Ternary.SorrelStep
