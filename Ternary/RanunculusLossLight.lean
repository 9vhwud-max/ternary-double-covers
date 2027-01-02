import Ternary.RanunculusLossLoss

/-! An extra positive if every coefficient is at most one. -/
namespace Ternary.RanunculusLoss
open Cycle Lift
set_option maxHeartbeats 24610000
set_option maxRecDepth 24616

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
open RanunculusSigns
open RanunculusLine
open RanunculusSmall
open RanunculusSpread
open RanunculusCapacity
theorem light (h : FullLine X s f) (hl : ∀ a ∈ X, f a ≤ 1) :
    6 + singles X s f ≤ 2 * countPos X f := by
  have he := rowCount X s f
  have ht := three (fun i => countPos X (rowAt s f i)) 2
    (fun i => atLeastTwo (h i) (restrictUnit s hl i))
  omega

end Ternary.RanunculusLoss
