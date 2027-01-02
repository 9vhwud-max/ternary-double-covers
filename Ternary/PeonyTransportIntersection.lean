import Ternary.PeonyOrderPerm

/-! The positive intersection ignores test order. -/
namespace Ternary.PeonyTransport
open Cycle Lift
set_option maxHeartbeats 22070000
set_option maxRecDepth 22076

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
theorem kept (e : P.Perm Q) (X : List α) :
    keep X P=keep X Q := by
  induction e generalizing X with
  | nil => rfl
  | cons p _ ih => exact ih (X.filter p)
  | swap p q _ => rw [step,step,step,step,NemesiaExchange.commute]
  | trans _ _ f g => exact (f _).trans (g _)

end Ternary.PeonyTransport
