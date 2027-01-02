import Ternary.RanunculusRowsTurns

/-! Combine the two singleton budgets. -/
namespace Ternary.RanunculusSum
open Cycle Lift
set_option maxHeartbeats 24670000
set_option maxRecDepth 24676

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
theorem fullBudget (h : Square X s t f) :
    12 + singles X s f + singles X t f ≤ 4 * countPos X f := by
  have := RanunculusRows.six h
  have := RanunculusRows.six (RanunculusData.reverse h)
  omega

end Ternary.RanunculusSum
