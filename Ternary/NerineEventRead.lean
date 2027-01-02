import Ternary.NemesiaLengthCounterexample

/-! Restrict an occurrence list to the intersection of selected events. -/
namespace Ternary.NerineEvent
open Cycle Lift
set_option maxHeartbeats 20850000
set_option maxRecDepth 20856

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
def keep (X : List α) : List (α → Bool) → List α
  | [] => X
  | p::P => keep (X.filter p) P

theorem step (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    keep X (p::P) = keep (X.filter p) P := rfl

end Ternary.NerineEvent
