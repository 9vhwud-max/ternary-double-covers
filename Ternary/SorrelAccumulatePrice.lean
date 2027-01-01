import Ternary.SorrelAccumulatePlan

/-! Factoring the common rate by free directions. -/
namespace Ternary.SorrelAccumulate
open Cycle Lift
set_option maxHeartbeats 14860000
set_option maxRecDepth 14866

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
def bridge (z : Rat) := z+leak*(1-z)

theorem frozen (z : Rat) (a : Letter) :
    rate (localWeight z (some a)) shrink=1 := by
  have t : ∀ v : Letter, v=0 ∨ v=1 ∨ v=2 := by decide
  rcases t a with r|r|r <;> simp [rate,cash,localWeight,r] <;> grind

theorem free (z : Rat) : rate (localWeight z none) shrink=3*bridge z := by
  have k : 2*bulk=3 := by decide +kernel
  simp only [rate,cash,localWeight,bridge,shrink]
  grind

theorem cost (z : Rat) (x : Face n) :
    product (plan z x) shrink=(3*bridge z)^count x := by
  induction n with
  | zero => exact (Rat.pow_zero _).symm
  | succ n ih =>
    rw [product,plan,count]
    cases h : x.1 with
    | none =>
      rw [free,ih]
      simp only [Option.isNone,ite_true,Rat.pow_succ,Rat.mul_comm (3*bridge z)]
    | some a =>
      rw [frozen,ih,Rat.one_mul]
      simp

end Ternary.SorrelAccumulate
