import Ternary.RanunculusSlotSlot

/-! Sum the three positive physical readings. -/
namespace Ternary.RanunculusSlot
open Cycle Lift
set_option maxHeartbeats 24530000
set_option maxRecDepth 24536

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
theorem physical (b : Side) (z : Int) (i : Fin 3) :
    pos (readAt b z i) = pos z * b.hit i := by
  have h : b.hit i = 0 ∨ b.hit i = 1 := by
    cases b <;> rename_i v <;> revert v i <;> decide
  rcases h with h|h <;> simp [readAt,h,pos]

theorem letters (b : Side) (z : Int) :
    tri (fun i => pos (readAt b z i)) + pos z * small b = 2 * pos z := by
  simp only [physical,tri,← Nat.mul_add]
  rw [show b.hit 0 + b.hit 1 + b.hit 2 + small b = 2 from priceSize b,Nat.mul_comm]

end Ternary.RanunculusSlot
