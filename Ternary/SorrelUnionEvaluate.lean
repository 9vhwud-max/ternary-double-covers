import Ternary.SorrelUnionVolume

/-! Each occurrence receives a power of the singleton variable. -/
namespace Ternary.SorrelUnion
open Cycle Lift
set_option maxHeartbeats 14870000
set_option maxRecDepth 14876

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
theorem free (z : Rat) (s : Side) :
    fee (localWeight z none) s=(size s:Rat)*z^thin s := by
  cases s with
  | one _ => rw [SorrelTotal.one,thin,size,Rat.pow_one]; simp [localWeight]
  | omitOne _ =>
    rw [SorrelTotal.pair,thin,size,Rat.pow_zero]
    simp only [localWeight,cash,Rat.natCast_ofNat]
    grind

theorem localId (z : Rat) (s : Side) (t : Symbol) :
    fee (localWeight z t) s=(span t s:Rat)*z^(if t.isNone then thin s else 0) := by
  cases t with
  | none => exact free _ _
  | some a => simpa [span] using frozen z a s

theorem value (z : Rat) (x : Face n) (b : Box n) :
    load (plan z x) b=(vol x b:Rat)*z^singletons x b := by
  induction n with
  | zero => rw [vol,singletons,Rat.pow_zero,Rat.mul_one]; rfl
  | succ n ih =>
    rw [load,plan,vol,singletons,Rat.natCast_mul,localId,ih,pAdd]
    grind

end Ternary.SorrelUnion
