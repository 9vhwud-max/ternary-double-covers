import Ternary.SorrelUpperFace

/-! The face inequality as an additive test on the original list. -/
namespace Ternary.SorrelUpper
open Cycle Lift
set_option maxHeartbeats 14790000
set_option maxRecDepth 14796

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
open SorrelCount (onFace separated unique)
theorem total (A : List (Box n)) (x : Face n) :
    tot A (fun b => if fits x b then 1 else 0)=((A.filter (fits x)).length:Rat) := by
  have a := SorrelExchange.takeIf A (fits x) (fun _ => 1)
  rw [SorrelSum.constant,Rat.mul_one] at a
  exact a.symm

theorem test (h : Double A) (x : Face n) :
    tot A (fun b => if fits x b then 1 else 0)≤price (count x) := by
  rw [total]
  exact face h x

end Ternary.SorrelUpper
