import Ternary.RanunculusCornerLine

/-! The retained two-dimensional equation. -/
namespace Ternary.RanunculusFlow
open Cycle Lift
set_option maxHeartbeats 24740000
set_option maxRecDepth 24746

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
theorem square {B : α → Box 2} (h : Sheet X B f) :
    Square X (fun a => (B a).1) (fun a => (B a).2.1) f := by
  intro i j
  simpa only [hit,Nat.mul_one,Int.natCast_mul,rowAt,readAt,Int.mul_assoc] using h (i,j,())

end Ternary.RanunculusFlow
