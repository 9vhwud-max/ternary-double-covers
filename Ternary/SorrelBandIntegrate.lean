import Ternary.SorrelBandLocal

/-! Product tests indexed by faces. -/
namespace Ternary.SorrelBand
open Cycle Lift
set_option maxHeartbeats 14800000
set_option maxRecDepth 14806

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

def Positive : {n : Nat} → Plan n → Prop
  | 0,_ => True
  | _+1,W => (∀ t, 0≤W.1 t) ∧ Positive W.2

def integrate : {n : Nat} → Plan n → (Face n → Rat) → Rat
  | 0,_,f => f ()
  | _+1,W,f => apply4 W.1 fun t => integrate W.2 (fun x => f (t,x))

theorem monotone {W : Plan n} {f g : Face n → Rat} (h : Positive W)
    (p : ∀ x, f x≤g x) : integrate W f≤integrate W g := by
  induction n with
  | zero => exact p ()
  | succ n ih =>
    rw [Positive] at h
    rw [integrate,integrate]
    apply mono h.1
    intro t
    exact ih h.2 (fun x => p (t,x))

end Ternary.SorrelBand
