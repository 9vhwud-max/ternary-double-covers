import Ternary.NerineExtractBasis

/-! Keep a fair extra coordinate in the detecting list. -/
namespace Ternary.NerineExtract
open Cycle Lift
set_option maxHeartbeats 21030000
set_option maxRecDepth 21036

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
open NerineForced
theorem adjoin (h : Frame X P R) (e : Fair X (p::R)) :
    Frame X (p::P) (p::R) := by
  refine ⟨h.1.cons_cons _,e,?_⟩
  intro x a y b z c w d r q v
  rcases List.mem_cons.mp v with g | g
  · subst q
    exact r _ List.mem_cons_self
  exact h.2.2 x a y b z c w d
    (weaken r (fun _ t => List.mem_cons_of_mem _ t)) _ g

end Ternary.NerineExtract
