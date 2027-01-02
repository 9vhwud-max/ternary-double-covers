import Ternary.PeonyTransportIntersection

/-! All positional bills transfer exactly. -/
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
theorem price (e : P.Perm Q) (X : List α) : bill X P=bill X Q := by
  rw [bill,bill,e.length_eq,kept e]

theorem transport (e : P.Perm Q) (h : S.Sublist Q) (X : List α) :
    ∃ R, R.Sublist P ∧ R.length=S.length ∧ bill X R=bill X S := by
  obtain ⟨R,b,t⟩ := transfer e.symm h
  exact ⟨R,b,t.length_eq.symm,(price t X).symm⟩

end Ternary.PeonyTransport
