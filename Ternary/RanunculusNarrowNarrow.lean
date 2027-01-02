import Ternary.RanunculusSumJoint

/-! Three positive occurrences force all pairs. -/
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
theorem threePos (h : Square X s t f) : 3 ≤ countPos X f := by
  have := RanunculusRows.six h
  omega

theorem onlyPairs (h : Square X s t f) (hp : countPos X f = 3) :
    singles X s f = 0 ∧ singles X t f = 0 := by
  have := fullBudget h
  omega

end Ternary.RanunculusNarrow
