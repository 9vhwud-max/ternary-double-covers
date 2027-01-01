import Ternary.SorrelGeneralMoment

/-! Constant and first-degree face terms. -/
namespace Ternary.SorrelUniversal
open Cycle Lift
set_option maxHeartbeats 14890000
set_option maxRecDepth 14896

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
def closed (W : Plan n) := integrate W (fun x => if count x=0 then 1 else 0)

theorem closedNext (W : Plan (n+1)) :
    closed W=cash W.1*closed W.2 := by
  unfold closed
  rw [integrate]
  simp only [apply4,count,Option.isNone,Bool.false_eq_true,ite_true,ite_false,
    Nat.succ_ne_zero,SorrelGate.zero,cash]
  grind

theorem axisNext (W : Plan (n+1)) :
    axis W=W.1 none*closed W.2+cash W.1*axis W.2 := by
  unfold axis closed
  rw [integrate]
  simp only [apply4,count,Option.isNone,Bool.false_eq_true,ite_true,ite_false,
    Nat.succ.injEq,cash]
  grind

end Ternary.SorrelUniversal
