import Ternary.SorrelUnionEvaluate

/-! The generating polynomial of incidence weights. -/
namespace Ternary.SorrelGeneral
open Cycle Lift
set_option maxHeartbeats 14880000
set_option maxRecDepth 14886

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
def mass (A : List (Box n)) (x : Face n) (z : Rat) :=
  tot A (fun b => (vol x b:Rat)*z^singletons x b)

theorem identify (A : List (Box n)) (x : Face n) (z : Rat) :
    mass A x z=total (plan z x) A := by
  unfold mass total
  apply SorrelSum.same
  exact fun b _ => (SorrelUnion.value z x b).symm

end Ternary.SorrelGeneral
