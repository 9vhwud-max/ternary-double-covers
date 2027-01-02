import Ternary.WhydahDirection
import Ternary.MaskSplitSparse

/-! One physical reading and the price of a singleton. -/
namespace Ternary.RanunculusSlot
open Cycle Lift
set_option maxHeartbeats 24530000
set_option maxRecDepth 24536

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
def small : Side → Nat
  | .one _ => 1
  | .omitOne _ => 0

def readAt (b : Side) (z : Int) (i : Fin 3) := z * (b.hit i : Int)

def tri (h : Fin 3 → Nat) := h 0 + h 1 + h 2

theorem priceSize (b : Side) : tri (Side.hit b) + small b = 2 := by
  cases b <;> rename_i v <;> revert v <;> decide

end Ternary.RanunculusSlot
