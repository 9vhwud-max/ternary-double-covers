import Ternary.PeonyRootShortest

/-! Isolate the first comparison as an even parity test. -/
namespace Ternary.PeonyRoot
open Cycle Lift
set_option maxHeartbeats 22110000
set_option maxRecDepth 22116

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
theorem pivot (h : Safe X (p::R) (p::R).length)
    (b : bill X (p::R)=2*X.length) :
    Fair X R ∧ ∀ x∈X, p x=code R x := by
  have g := strict h b
  refine ⟨trailing g,?_⟩
  intro x t
  have a := NerineRelation.read (b:=true) g b t
  rw [more] at a
  exact beq_iff_eq.mp a

end Ternary.PeonyRoot
