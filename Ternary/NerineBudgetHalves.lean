import Ternary.NerineBudgetNormalize

/-! The two normalized children count the parent twice. -/
namespace Ternary.NerineBudget
open Cycle Lift
set_option maxHeartbeats 20870000
set_option maxRecDepth 20876

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
theorem halves (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    bill X (p::P)+bill X ((fun x => !p x)::P)=2*bill X P := by
  rw [next,next,←Nat.mul_add]
  unfold bill
  rw [←Nat.mul_add,divide]

end Ternary.NerineBudget
