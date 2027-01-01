import Ternary.SorrelConstantSum

/-! A simultaneous product inequality for any nonnegative plan. -/
namespace Ternary.SorrelConstant
open Cycle Lift
set_option maxHeartbeats 14840000
set_option maxRecDepth 14846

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
def shrink : Rat := bulk*leak

theorem priced (k : Nat) : leak*price k≤2*shrink^k := by
  by_cases h : k=1
  · subst k
    unfold price shrink
    rw [ite_eq_left rfl,Rat.pow_one]
    decide +kernel
  rw [price,ite_eq_right h]
  have p : 0≤2*(bulk*leak)^k :=
    Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by decide +kernel))
  have z := Rat.mul_le_mul_of_nonneg_right SorrelStep.below p
  rw [Rat.one_mul] at z
  exact z

theorem tensor (h : Double A) (s : Positive W) :
    leak*total W A≤2*product W shrink := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (bound h s)
    (Rat.le_of_lt SorrelStep.positive))
  rw [←SorrelGate.scale,←SorrelScale.polynomial,←SorrelGate.scale]
  exact SorrelBand.monotone s (fun x => priced _)

end Ternary.SorrelConstant
