import Ternary.SorrelTotalLoad

/-! Summing over the full double cover. -/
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
def total (W : Plan n) (A : List (Box n)) := tot A (load W)

theorem expansion (W : Plan n) (A : List (Box n)) :
    total W A=integrate W (fun x => tot A (fun b => if fits x b then 1 else 0)) := by
  rw [SorrelGate.commute]
  simp only [SorrelTotal.occurrence,total]

theorem bound (h : Double A) (s : Positive W) :
    total W A≤integrate W (fun x => price (count x)) := by
  rw [expansion]
  exact SorrelBand.monotone s (SorrelUpper.test h)

end Ternary.SorrelConstant
