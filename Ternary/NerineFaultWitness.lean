import Ternary.NerineSupportTail

/-! A failed balance test gives an unequal positive marginal. -/
namespace Ternary.NerineFault
open Cycle Lift
set_option maxHeartbeats 20950000
set_option maxRecDepth 20956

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
def Fault (X : List α) (P : List (α → Bool)) :=
  Strict X P ∧ bill X P≠X.length

theorem unequal (h : ¬Fair X P) :
    ∃ Q, Q.Sublist P ∧ bill X Q≠X.length := by
  apply Classical.byContradiction
  intro z
  exact h (fun Q e => Classical.byContradiction (fun w => z ⟨Q,e,w⟩))

end Ternary.NerineFault
