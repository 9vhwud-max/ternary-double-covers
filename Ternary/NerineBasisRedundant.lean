import Ternary.NerineExtractAdjoin

/-! A signed parity needs no extra detecting coordinate. -/
namespace Ternary.NerineBasis
open Cycle Lift
set_option maxHeartbeats 21040000
set_option maxRecDepth 21046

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
open NerineExtract
theorem redundant (h : Frame X P R) (i : Integral X (p::R))
    (u : ¬Fair X (p::R)) : Frame X (p::P) R := by
  refine ⟨h.1.cons _,h.2.1,?_⟩
  intro x a y b z c w d r q v
  rcases List.mem_cons.mp v with g | g
  · subst q
    exact extend h.2.1 i u a b c d r
  exact h.2.2 x a y b z c w d r _ g

end Ternary.NerineBasis
