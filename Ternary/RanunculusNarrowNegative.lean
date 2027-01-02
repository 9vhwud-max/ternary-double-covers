import Ternary.RanunculusNarrowNarrow

/-! At least three distinct negative occurrences on the same square. -/
namespace Ternary.RanunculusNarrow
open Cycle Lift
set_option maxHeartbeats 24680000
set_option maxRecDepth 24686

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
open RanunculusConvert
open RanunculusData
open RanunculusRows
open RanunculusSum
theorem fourPrice (h : Square X s t f) :
    15 ≤ 4 * countPos X f + debt X s t f := by
  have := fullBudget h
  have := markedBudget h
  omega

theorem threeNeg (h : Square X s t f) (hp : countPos X f = 3) :
    3 ≤ debt X s t f := by
  have := fourPrice h
  omega

end Ternary.RanunculusNarrow
