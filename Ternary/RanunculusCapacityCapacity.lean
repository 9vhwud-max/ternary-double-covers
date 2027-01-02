import Ternary.RanunculusSpreadTwo

/-! The total number of successful complementary readings. -/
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
def tax (X : List α) (s : α → Side) (f : α → Int) := total X (fun a => fee (s a) (f a))

theorem countTurns (X : List α) (s : α → Side) (f : α → Int) :
    tri (fun i => countPos X (fun a => turn (s a) (f a) i)) =
    countPos X f + tax X s f := by
  unfold countPos tax
  rw [exchange X (fun a i => pos (turn (s a) (f a) i))]
  simp only [turns,total_plus]

end Ternary.RanunculusCapacity
