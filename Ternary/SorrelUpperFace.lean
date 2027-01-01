import Ternary.SorrelCountSeparation

/-! Explicit bounds on the full pair part of any actual face. -/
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
theorem face (h : Double A) (x : Face n) :
    ((A.filter (fits x)).length:Rat)≤price (count x) := by
  have u := SorrelTail.all (separated h x) (unique x _)
  rw [List.length_range,SorrelCount.read] at u
  exact u

theorem blocksBound (h : Double A) (x : Face n) :
    ((A.filter (fits x)).length:Rat)<6*bulk^(count x)*decay^(blocks (count x)) := by
  have u := SorrelSignals.trifferent (separated h x) (unique x _)
  rw [List.length_range,SorrelCount.read] at u
  exact u

end Ternary.SorrelUpper
