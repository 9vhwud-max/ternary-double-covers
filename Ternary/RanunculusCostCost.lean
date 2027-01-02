import Ternary.RanunculusFlowTrigger

/-! Strict prices for a sheet of unit positive coefficients. -/
namespace Ternary.RanunculusCost
open Cycle Lift
set_option maxHeartbeats 24750000
set_option maxRecDepth 24756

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
open RanunculusConvert
open RanunculusData
open RanunculusRows
open RanunculusSum
open RanunculusNarrow
open RanunculusPair
open RanunculusPrice
open RanunculusForced
open RanunculusBound
open RanunculusCorner
open RanunculusFlow
theorem strictSheet {B : α → Box k} (h : Sheet X B f) (hk : k ≤ 2)
    (hl : ∀ a ∈ X, f a ≤ 1) : 2^k < countPos X f := by
  match k with
  | 0 => exact atLeastTwo (point h) hl
  | 1 =>
    have := light (line h) hl
    omega
  | 2 => exact five (RanunculusFlow.square h) hl
  | _+3 => omega

end Ternary.RanunculusCost
