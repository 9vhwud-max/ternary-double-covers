import Ternary.NerineCellsFilter

/-! Equality on the detecting bits gives equality of all answers. -/
namespace Ternary.NerineRealize
open Cycle Lift
set_option maxHeartbeats 21060000
set_option maxRecDepth 21066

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
open NerineBasis
open NerineCells
theorem same (h : Frame X P R) (a : x∈X) (b : y∈X) :
    (∀ p∈P, p y=p x) ↔ ∀ p∈R, p y=p x := by
  constructor
  · exact fun w p e => w p (h.1.subset e)
  intro u p e
  have t : Quad R x x x y := by
    intro q g
    rw [u q g]
    cases q x <;> rfl
  have f := h.2.2 x a x a x a y b t p e
  rw [f]
  cases p x <;> rfl

end Ternary.NerineRealize
