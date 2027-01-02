import Ternary.PeonyRestExtend

/-! Extend the short positive trigger to a maximal frame. -/
namespace Ternary.PeonyFeed
open Cycle Lift
set_option maxHeartbeats 22150000
set_option maxRecDepth 22156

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
open PeonyOrigin
open PeonyChoose
open PeonyRest
theorem complete (h : Safe X P k) (b : Doubles X P) :
    ∃ p R B Q, P.Perm (p::((R++B)++Q)) ∧ k≤R.length+1 ∧ Maximal X p R B Q := by
  obtain ⟨p,R,L,g,v,t,f,l⟩ := start h b
  obtain ⟨B,Q,e,c⟩ := PeonyRest.extend (begin_base t f l) (Nat.le_refl _)
  rw [List.append_nil] at e
  exact ⟨_,_,_,_,g.trans e,v,c⟩

end Ternary.PeonyFeed
