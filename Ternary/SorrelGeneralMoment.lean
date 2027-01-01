import Ternary.SorrelGeneralIdentify

/-! A simultaneous inequality on every face and at every tilt. -/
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
theorem moment (h : Double A) (x : Face n) (u : 0≤a) (v : a≤1) :
    leak*mass A x a ≤2*(3*bridge a)^count x := by
  rw [identify,←SorrelAccumulate.cost]
  exact SorrelConstant.tensor h (SorrelAccumulate.positive u v _)

theorem sharp (h : Double A) (x : Face n) (u : 0≤a) (v : a≤1) :
    mass A x a ≤2*(3*bridge a)^count x+3*(1-leak)*SorrelControl.axis (plan a x) := by
  rw [identify,←SorrelAccumulate.cost]
  exact SorrelControl.refined h (SorrelAccumulate.positive u v _)

end Ternary.SorrelGeneral
