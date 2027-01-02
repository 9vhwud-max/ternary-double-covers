import Ternary.NerineFaultMinimal

/-! The empty sublist cannot be the first failure. -/
namespace Ternary.NerineFirst
open Cycle Lift
set_option maxHeartbeats 20960000
set_option maxRecDepth 20966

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
theorem nonempty (h : Fault X P) : P ≠ [] := by
  intro t
  rw [t] at h
  exact h.2 (zero _)

end Ternary.NerineFirst
