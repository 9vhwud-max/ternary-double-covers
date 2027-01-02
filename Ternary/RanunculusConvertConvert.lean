import Ternary.RanunculusSingleJoint

/-! Joint incidence costs on the same list. -/
namespace Ternary.RanunculusConvert
open Cycle Lift
set_option maxHeartbeats 24640000
set_option maxRecDepth 24646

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
open RanunculusSingle
theorem pairBudget (X : List α) (s t : α → Side) (f : α → Int) :
    bill X s t f + bill X t s f ≤ 2 * (singles X s f + singles X t f + debt X s t f) := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons a X ih =>
    unfold RanunculusBill.bill singles debt at *
    simp only [total_cons]
    have := twoWays (s a) (t a) (f a)
    omega

end Ternary.RanunculusConvert
