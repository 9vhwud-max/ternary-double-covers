import Ternary.NerineBasisRedundant

/-! Integral positive moments yield a fair detecting sublist. -/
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
theorem frame (i : Integral X P) : ∃ R, Frame X P R := by
  induction P with
  | nil => exact ⟨[],blank X⟩
  | cons p P ih =>
    obtain ⟨R,h⟩ := ih (sub i ((List.Sublist.refl _).cons _))
    by_cases a : Fair X (p::R)
    · exact ⟨p::R,adjoin h a⟩
    exact ⟨R,redundant h (sub i (h.1.cons_cons _)) a⟩

end Ternary.NerineBasis
