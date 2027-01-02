import Ternary.RanunculusDataBoth

/-! Add the row demands. -/
namespace Ternary.RanunculusRows
open Cycle Lift
set_option maxHeartbeats 24660000
set_option maxRecDepth 24666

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
theorem six (h : Square X s t f) :
    6 + singles X s f ≤ 2 * countPos X f := by
  have ht := three (fun i => countPos X (rowAt s f i)) 2 (fun i => lineTwo (h i))
  have := rowCount X s f
  omega

end Ternary.RanunculusRows
