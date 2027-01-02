import Ternary.RanunculusLossLight

/-! The charge in each physical row. -/
namespace Ternary.RanunculusBill
open Cycle Lift
set_option maxHeartbeats 24620000
set_option maxRecDepth 24626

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
open RanunculusCapacity
open RanunculusLoss
def unitBill (b c : Side) (z : Int) := (2 - small b) * fee c z

theorem lineBill (b c : Side) (z : Int) :
    tri (fun i => fee c (readAt b z i)) = unitBill b c z := by
  have aux (i : Fin 3) : fee c (readAt b z i) = fee c z * b.hit i := by
    have hn : -readAt b z i = readAt b (-z) i := by simp [readAt,Int.neg_mul]
    simp only [RanunculusSigns.fee,hn,physical,← Nat.add_mul]
    exact Nat.mul_right_comm _ _ _
  simp only [aux,triScale,unitBill]
  have he : 2 - small b = tri (Side.hit b) := by have := priceSize b; omega
  rw [he,Nat.mul_comm]

end Ternary.RanunculusBill
