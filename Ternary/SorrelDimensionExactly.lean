import Ternary.SorrelUniversalConstant

/-! The contribution of a single free test. -/
namespace Ternary.SorrelDimension
open Cycle Lift
set_option maxHeartbeats 14900000
set_option maxRecDepth 14906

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
def lone (z : Rat) (m : Nat) := (m:Rat)*(2*(1-z))*(3*z)^(m-1)

theorem next (z : Rat) (m : Nat) :
    lone z (m+1)=2*(1-z)*(3*z)^m+3*z*lone z m := by
  cases m with
  | zero => simp [lone]; grind
  | succ m =>
    unfold lone
    simp only [Nat.add_sub_cancel,Rat.natCast_add,show ((1:Nat):Rat)=1 by decide]
    rw [Rat.pow_succ (3*z) m]
    grind

theorem coefficient (z : Rat) (x : Face n) :
    axis (plan z x)=lone z (count x) := by
  induction n with
  | zero =>
    change (0:Rat)=lone z 0
    simp [lone]
  | succ n ih =>
    rw [SorrelUniversal.axisNext,plan,count]
    cases e : x.1 with
    | none =>
      rw [SorrelUniversal.openCost,SorrelUniversal.amount,ih]
      exact (next z _).symm
    | some a =>
      rw [SorrelUniversal.freeze,ih,Rat.one_mul]
      simp [localWeight,Rat.zero_add]

end Ternary.SorrelDimension
