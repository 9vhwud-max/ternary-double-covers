import Ternary.RanunculusDataData

/-! The two orders are interchangeable. -/
namespace Ternary.RanunculusData
open Cycle Lift
set_option maxHeartbeats 24650000
set_option maxRecDepth 24656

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
theorem reverse (h : Square X s t f) : Square X t s f := by
  intro i j
  have := grid h j i
  simp only [readAt,rowAt,Int.mul_assoc]
  simpa only [Int.natCast_mul,Int.mul_comm (↑((s _).hit j) : Int)] using this

end Ternary.RanunculusData
