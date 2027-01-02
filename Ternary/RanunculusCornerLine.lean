import Ternary.RanunculusCornerCorner

/-! A retained axis counts two positives even with negative totals elsewhere. -/
namespace Ternary.RanunculusCorner
open Cycle Lift
set_option maxHeartbeats 24730000
set_option maxRecDepth 24736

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
theorem line {B : α → Box 1} (h : Sheet X B f) : FullLine X (fun a => (B a).1) f := by
  intro i
  simpa only [hit,Nat.mul_one,readAt] using h (i,())

end Ternary.RanunculusCorner
