import Ternary.SorrelUniversalRecurrence

/-! The constant face term for the tilted plan. -/
namespace Ternary.SorrelUniversal
open Cycle Lift
set_option maxHeartbeats 14890000
set_option maxRecDepth 14896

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
theorem freeze (z : Rat) (a : Letter) :
    cash (localWeight z (some a))=1 := by
  have h := SorrelAccumulate.frozen z a
  unfold rate at h
  simpa only [localWeight,Rat.mul_zero,Rat.add_zero] using h

theorem openCost (z : Rat) : cash (localWeight z none)=3*z := by
  simp only [cash,localWeight]
  grind

theorem amount (z : Rat) (x : Face n) : closed (plan z x)=(3*z)^count x := by
  induction n with
  | zero => exact (Rat.pow_zero _).symm
  | succ n ih =>
    rw [closedNext,plan,count]
    cases e : x.1 with
    | none =>
      rw [openCost,ih]
      simp only [Option.isNone,ite_true,Rat.pow_succ,Rat.mul_comm (3*z)]
    | some a =>
      rw [freeze,ih,Rat.one_mul]
      simp

end Ternary.SorrelUniversal
