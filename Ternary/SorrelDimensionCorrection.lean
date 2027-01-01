import Ternary.SorrelDimensionExactly

/-! Explicit error term for every face and tilt. -/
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
theorem correction (h : Double A) (x : Face n) (u : 0≤a) (v : a≤1) :
    mass A x a≤2*(3*bridge a)^count x+3*(1-leak)*lone a (count x) := by
  have t := SorrelGeneral.sharp h x u v
  rwa [coefficient] at t

end Ternary.SorrelDimension
