import Ternary.NerineRelationRead

/-! A minimal integral failure creates a pointwise parity relation. -/
namespace Ternary.NerineRelation
open Cycle Lift
set_option maxHeartbeats 21000000
set_option maxRecDepth 21006

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
theorem law (h : Fault X P) (g : Integral X P) :
    ∃ b, ∀ z∈X, code P z=b := by
  cases P with
  | nil => exact False.elim (nonempty h rfl)
  | cons p P =>
    obtain ⟨b,a⟩ := range h g
    exact ⟨b,fun _ v => read h.1 a v⟩

end Ternary.NerineRelation
