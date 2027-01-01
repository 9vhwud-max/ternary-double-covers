import Ternary.SorrelTotalWeights

/-! A product formula for the contribution of a box. -/
namespace Ternary.SorrelTotal
open Cycle Lift
set_option maxHeartbeats 14830000
set_option maxRecDepth 14836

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
theorem occurrence (W : Plan n) (b : Box n) :
    integrate W (fun x => if fits x b then 1 else 0)=load W b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [integrate,load,fee,Rat.mul_comm _ (load _ _),←SorrelBand.scale]
    apply congrArg
    funext t
    by_cases s : good t b.1
    · simpa only [fits,s,Bool.true_and,ite_true,Rat.mul_one] using ih W.2 b.2
    simp only [fits,s,Bool.false_and,Bool.false_eq_true,ite_false,Rat.mul_zero]
    exact SorrelGate.zero _

end Ternary.SorrelTotal
