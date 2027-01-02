import Ternary.PeonyGateSmaller

/-! Select a minimum delay witness with all its data. -/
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
theorem shortest (h : Safe X P k) (u : S.Sublist P)
    (b : bill X S=2*X.length) (l : S.length≤n) :
    ∃ U, U.Sublist P ∧ k≤U.length ∧ Safe X P U.length ∧ bill X U=2*X.length := by
  induction n generalizing S with
  | zero =>
    have e : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst S
    rw [zero] at b
    have v := h.pos
    omega
  | succ n ih =>
    by_cases a : ∀ R, R.Sublist P → bill X R=2*X.length → S.length≤R.length
    · exact ⟨S,u,h.delay _ u b,⟨h.pos,h.exacts,h.cap,a⟩,b⟩
    have g : ∃ R, R.Sublist P ∧ bill X R=2*X.length ∧ R.length<S.length := by
      apply Classical.byContradiction
      intro w
      apply a
      exact fun R e t => Nat.le_of_not_gt (fun j => w ⟨R,e,t,j⟩)
    obtain ⟨R,r,s,t⟩ := g
    exact ih r s (by omega)

end Ternary.PeonyRoot
