import Ternary.RanunculusLineLine

/-! Complement the physical equations. -/
namespace Ternary.RanunculusLine
open Cycle Lift
set_option maxHeartbeats 24570000
set_option maxRecDepth 24576

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
open RanunculusSigns
theorem turnedSum (X : List α) (s : α → Side) (f : α → Int) (i : Fin 3) :
    zsum X (fun a => turn (s a) (f a) i) =
    zsum X (fun a => readAt (s a) (f a) 0) + zsum X (fun a => readAt (s a) (f a) 1) +
    zsum X (fun a => readAt (s a) (f a) 2) - 2 * zsum X (fun a => readAt (s a) (f a) i) := by
  induction X with
  | nil => rfl
  | cons a X ih => simp only [zsum_cons,ih]; rw [unfoldTurn]; omega

theorem dualLine (h : FullLine X s f) (i : Fin 3) :
    zsum X (fun a => turn (s a) (f a) i) = 2 := by
  rw [turnedSum,h 0,h 1,h 2,h i]
  decide

end Ternary.RanunculusLine
