import Ternary.PeonyRootPivot

/-! Put a shortest positive trigger first. -/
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
def Doubles (X : List α) (P : List (α → Bool)) :=
  ∃ S, S.Sublist P ∧ bill X S=2*X.length

theorem start (h : Safe X P k) (b : Doubles X P) :
    ∃ p R Q, P.Perm (p::(R++Q)) ∧ k≤R.length+1 ∧
      Safe X (p::(R++Q)) (R.length+1) ∧ Fair X R ∧ ∀ x∈X, p x=code R x := by
  obtain ⟨S,e,s⟩ := b
  obtain ⟨U,u,l,v,t⟩ := shortest h e s (Nat.le_refl _)
  obtain ⟨Q,g⟩ := u.exists_perm_append
  cases U with
  | nil =>
    rw [zero] at t
    have j := h.pos
    omega
  | cons p R => exact ⟨p,R,Q,g,l,permute g v,pivot (shorten v u) t⟩

end Ternary.PeonyOrigin
