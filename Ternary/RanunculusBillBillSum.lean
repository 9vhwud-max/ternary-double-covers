import Ternary.RanunculusBillBill

/-! Sum the charges along the first coordinate. -/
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
def bill (X : List α) (s t : α → Side) (f : α → Int) :=
  total X (fun a => unitBill (s a) (t a) (f a))

theorem taxRows (X : List α) (s t : α → Side) (f : α → Int) :
    tri (fun i => tax X t (rowAt s f i)) = bill X s t f := by
  unfold tax bill rowAt
  rw [exchange X (fun a i => fee (t a) (readAt (s a) (f a) i))]
  simp only [lineBill]

end Ternary.RanunculusBill
