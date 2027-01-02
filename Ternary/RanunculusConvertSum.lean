import Ternary.RanunculusConvertConvert

/-! The two orientations have one negative budget. -/
namespace Ternary.RanunculusConvert
open Cycle Lift
set_option maxHeartbeats 24640000
set_option maxRecDepth 24646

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
open RanunculusLoss
open RanunculusBill
open RanunculusSingle
theorem allRows (X : List α) (s t : α → Side) (f : α → Int) :
    tri (fun i => countPos X (rowAt s f i) + tax X t (rowAt s f i)) +
    singles X s f = 2 * countPos X f + bill X s t f := by
  rw [triAdd,taxRows]
  have := rowCount X s f
  omega

end Ternary.RanunculusConvert
