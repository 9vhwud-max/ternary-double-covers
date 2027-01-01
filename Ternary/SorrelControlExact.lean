import Ternary.SorrelControlException

/-! A sharper heterogeneous inequality with an explicit correction. -/
namespace Ternary.SorrelControl
open Cycle Lift
set_option maxHeartbeats 14850000
set_option maxRecDepth 14856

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
theorem refined (h : Double A) (s : Positive W) :
    total W A≤2*product W shrink+3*(1-leak)*axis W := by
  rw [←integratePrice]
  exact SorrelConstant.bound h s

theorem noAxis (h : Double A) (s : Positive W) (z : axis W=0) :
    total W A≤2*product W shrink := by
  have k := refined h s
  rwa [z,Rat.mul_zero,Rat.add_zero] at k

end Ternary.SorrelControl
