import Ternary.RanunculusSlotLetters

/-! Three complementary signed readings. -/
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
def dual (b : Side) (i : Fin 3) : Int :=
  (b.hit 0 : Int) + b.hit 1 + b.hit 2 - 2 * b.hit i

def turn (b : Side) (z : Int) (i : Fin 3) := z * dual b i

theorem unfoldTurn (b : Side) (z : Int) (i : Fin 3) :
    turn b z i = readAt b z 0 + readAt b z 1 + readAt b z 2 - 2 * readAt b z i := by
  unfold turn dual readAt
  rw [Int.mul_sub,Int.mul_add,Int.mul_add,Int.mul_left_comm z 2]

end Ternary.RanunculusTurn
