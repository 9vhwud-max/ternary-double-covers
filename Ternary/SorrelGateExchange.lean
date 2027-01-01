import Ternary.SorrelGateLinear

/-! Exchanging face weights and occurrence sums. -/
namespace Ternary.SorrelGate
open Cycle Lift
set_option maxHeartbeats 14810000
set_option maxRecDepth 14816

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
theorem zero (W : Plan n) : integrate W (fun _ => 0)=0 := by
  have h := scale W (fun _ => 0) 0
  simpa only [Rat.zero_mul] using h

theorem commute (W : Plan n) (L : List ι) (F : Face n → ι → Rat) :
    integrate W (fun x => tot L (F x))=
      tot L (fun i => integrate W (fun x => F x i)) := by
  induction L with
  | nil => exact zero W
  | cons i L ih =>
    simp only [SorrelSum.cons]
    rw [add,ih]

end Ternary.SorrelGate
