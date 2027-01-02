import Ternary.RanunculusTurnTurn

/-! Count both signs for each side. -/
namespace Ternary.RanunculusTurn
open Cycle Lift
set_option maxHeartbeats 24540000
set_option maxRecDepth 24546

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
theorem signedTable (b : Side) :
    tri (fun i => pos (dual b i)) = 1 + small b ∧
    tri (fun i => pos (-dual b i)) = small b := by
  cases b <;> rename_i v <;> revert v <;> decide

end Ternary.RanunculusTurn
