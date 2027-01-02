import Ternary.RanunculusSmallSmall

/-! Every singleton uses one physical place. -/
namespace Ternary.RanunculusSmall
open Cycle Lift
set_option maxHeartbeats 24580000
set_option maxRecDepth 24586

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
theorem rowCount (X : List α) (s : α → Side) (f : α → Int) :
    tri (fun i => countPos X (rowAt s f i)) + singles X s f = 2 * countPos X f := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    unfold singles countPos at *
    simp only [total_cons,triAdd]
    have := letters (s a) (f a)
    unfold rowAt at *
    omega

end Ternary.RanunculusSmall
