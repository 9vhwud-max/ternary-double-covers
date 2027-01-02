import Ternary.NerineEventMembership

/-! Pass a further selection through every intersection. -/
namespace Ternary.NerineRegion
open Cycle Lift
set_option maxHeartbeats 20860000
set_option maxRecDepth 20866

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
theorem commute (X : List α) (P : List (α → Bool)) (q : α → Bool) :
    keep (X.filter q) P = (keep X P).filter q := by
  induction P generalizing X with
  | nil => rfl
  | cons p P ih =>
    rw [step,step,NemesiaExchange.commute,ih]

end Ternary.NerineRegion
