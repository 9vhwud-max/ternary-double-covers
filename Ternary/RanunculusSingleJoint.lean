import Ternary.RanunculusSingleSingle

/-! A common limit for both orientations. -/
namespace Ternary.RanunculusSingle
open Cycle Lift
set_option maxHeartbeats 24630000
set_option maxRecDepth 24636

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
open RanunculusBill
theorem twoWays (b c : Side) (z : Int) :
    unitBill b c z + unitBill c b z ≤
    2 * (pos z * small b + pos z * small c + marked b c z) := by
  cases b <;> cases c <;> simp [unitBill,RanunculusSigns.fee,marked,small] <;> omega

end Ternary.RanunculusSingle
