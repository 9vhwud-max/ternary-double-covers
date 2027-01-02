import Ternary.RanunculusCapacityCapacity

/-! An extra price when there are only two positives. -/
namespace Ternary.RanunculusCapacity
open Cycle Lift
set_option maxHeartbeats 24600000
set_option maxRecDepth 24606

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
theorem lineThree (h : FullLine X s f) :
    3 ≤ countPos X f + tax X s f := by
  rw [← countTurns]
  exact three (fun i => countPos X (fun a => turn (s a) (f a) i)) 1
    (fun i => signNeeded (dualLine h i))

end Ternary.RanunculusCapacity
