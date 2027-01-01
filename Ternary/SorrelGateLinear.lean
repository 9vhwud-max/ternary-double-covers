import Ternary.SorrelBandIntegrate

/-! Linearity of the face functional. -/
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
theorem add (W : Plan n) (f g : Face n → Rat) :
    integrate W (fun x => f x+g x)=integrate W f+integrate W g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [integrate,integrate,integrate,←SorrelBand.add]
    apply congrArg
    funext t
    exact ih W.2 _ _

theorem scale (W : Plan n) (f : Face n → Rat) (a : Rat) :
    integrate W (fun x => a*f x)=a*integrate W f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [integrate,integrate,←SorrelBand.scale]
    apply congrArg
    funext t
    exact ih W.2 _

end Ternary.SorrelGate
