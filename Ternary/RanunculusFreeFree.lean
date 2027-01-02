import Ternary.RanunculusConstantBalance

/-! Zero fixed ones at the origin. -/
namespace Ternary.RanunculusFree
open Cycle Lift
set_option maxHeartbeats 24790000
set_option maxRecDepth 24796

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
open RanunculusCost
open RanunculusToll
open RanunculusAggregate
open RanunculusConstant
variable {P : List (Panel d)}
def originBits : (d : Nat) → Word Bool d
  | 0 => ()
  | d+1 => (false,originBits d)

theorem origin (q : Panel d) (h : inside q (originBits d) = 1) : ones q = 0 := by
  induction q with
  | endp => rfl
  | keep q ih => exact ih h
  | fix t q ih =>
    cases t
    · exact ih h
    · contradiction

end Ternary.RanunculusFree
