import Ternary.RanunculusSumSum

/-! Use the negative occurrences just once. -/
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
theorem markedBudget (h : Square X s t f) :
    18 ≤ 4 * countPos X f + singles X s f + singles X t f + 2 * debt X s t f := by
  have := pairBudget X s t f
  have := nine h
  have := nine (RanunculusData.reverse h)
  omega

end Ternary.RanunculusSum
