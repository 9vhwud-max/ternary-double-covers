import Ternary.RanunculusBoundLine

/-! Exact data on up to two free axes. -/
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
def Sheet {k : Nat} (X : List α) (B : α → Box k) (f : α → Int) :=
  ∀ x, zsum X (fun a => f a * (hit (B a) x : Int)) = 2

theorem point {B : α → Box 0} (h : Sheet X B f) : zsum X f = 2 := by
  simpa only [hit,Int.natCast_one,Int.mul_one] using h ()

end Ternary.RanunculusCorner
