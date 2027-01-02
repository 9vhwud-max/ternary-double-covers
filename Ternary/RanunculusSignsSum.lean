import Ternary.RanunculusSignsSigns

/-! Exchange the letter and occurrence counts. -/
namespace Ternary.RanunculusSigns
open Cycle Lift
set_option maxHeartbeats 24560000
set_option maxRecDepth 24566

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
def countPos (X : List α) (f : α → Int) := total X (fun a => pos (f a))

theorem exchange (X : List α) (w : α → Fin 3 → Nat) :
    tri (fun i => total X (fun a => w a i)) = total X (fun a => tri (w a)) := by
  induction X with
  | nil => rfl
  | cons a X ih => simp only [total_cons,triAdd,ih]

end Ternary.RanunculusSigns
