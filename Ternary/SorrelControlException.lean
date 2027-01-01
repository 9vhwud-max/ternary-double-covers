import Ternary.SorrelConstantTensor

/-! Only the one-free-coordinate terms require correction. -/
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
def axis (W : Plan n) := integrate W (fun x => if count x=1 then 1 else 0)

theorem exactly (k : Nat) :
    price k=2*shrink^k+(3*(1-leak))*(if k=1 then 1 else 0) := by
  by_cases t : k=1
  · subst k
    unfold price shrink
    rw [ite_eq_left rfl,ite_eq_left rfl,Rat.pow_one]
    decide +kernel
  rw [price,ite_eq_right t,ite_eq_right t,Rat.mul_zero,Rat.add_zero]
  rfl

theorem integratePrice (W : Plan n) :
    integrate W (fun x => price (count x))=2*product W shrink+3*(1-leak)*axis W := by
  simp only [exactly,SorrelGate.add,SorrelGate.scale,SorrelScale.polynomial,axis]

end Ternary.SorrelControl
