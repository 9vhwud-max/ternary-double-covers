import Ternary.PeonyOriginStart

/-! Record a distinguished pivot and its remaining fair part. -/
namespace Ternary.PeonyOrigin
open Cycle Lift
set_option maxHeartbeats 22120000
set_option maxRecDepth 22126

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
open PeonyRoot
structure Base (X : List α) (p : α → Bool) (R B Q : List (α → Bool)) : Prop where
  safe : Safe X (p::((R++B)++Q)) (R.length+1)
  fair : Fair X (R++B)
  pivot : ∀ x∈X, p x=code R x

theorem begin_base (h : Safe X (p::(R++Q)) (R.length+1)) (b : Fair X R)
    (e : ∀ x∈X, p x=code R x) : Base X p R [] Q := by
  exact ⟨by simpa only [List.append_nil], by simpa only [List.append_nil],e⟩

end Ternary.PeonyOrigin
