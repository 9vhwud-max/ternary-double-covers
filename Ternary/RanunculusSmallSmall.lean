import Ternary.RanunculusLineDual

/-! Singleton incidence among positive terms. -/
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
def singles (X : List α) (s : α → Side) (f : α → Int) :=
  total X (fun a => pos (f a) * small (s a))

def rowAt (s : α → Side) (f : α → Int) (i : Fin 3) (a : α) := readAt (s a) (f a) i

theorem singlesLe (X : List α) (s : α → Side) (f : α → Int) :
    singles X s f ≤ countPos X f := by
  apply total_le
  intro a _
  cases s a <;> simp [small]

end Ternary.RanunculusSmall
