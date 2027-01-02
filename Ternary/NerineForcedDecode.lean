import Ternary.NerineCoupleParity

/-! A dependent test is a signed parity of balanced tests. -/
namespace Ternary.NerineForced
open Cycle Lift
set_option maxHeartbeats 21020000
set_option maxRecDepth 21026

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
open NerineRelation
open NerineCouple
theorem decode (h : Fair X P) (i : Integral X (p::P))
    (u : ¬Fair X (p::P)) :
    ∃ R, R.Sublist P ∧ ∃ b, ∀ z∈X, p z=(b == code R z) := by
  obtain ⟨R,a,d⟩ := involve h u
  obtain ⟨b,e⟩ := law d (sub i (a.cons_cons _))
  refine ⟨R,a,b,?_⟩
  intro z hz
  have t := e z hz
  rw [more] at t
  exact (show ∀ r s b : Bool, (r == s)=b → r=(b == s) from by decide) _ _ _ t

end Ternary.NerineForced
