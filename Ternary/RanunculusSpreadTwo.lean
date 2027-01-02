import Ternary.RanunculusSpreadSpread

/-! Two distinct positive occurrences suffice as the guaranteed count. -/
namespace Ternary.RanunculusSpread
open Cycle Lift
set_option maxHeartbeats 24590000
set_option maxRecDepth 24596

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
theorem lineTwo (h : FullLine X s f) : 2 ≤ countPos X f := by
  have he := rowCount X s f
  have ht := three (fun i => countPos X (rowAt s f i)) 1 (fun i => signNeeded (h i))
  omega

end Ternary.RanunculusSpread
