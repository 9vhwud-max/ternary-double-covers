import Ternary.RanunculusPairMiss

/-! Four positives unless three marked negatives occur together. -/
namespace Ternary.RanunculusPrice
open Cycle Lift
set_option maxHeartbeats 24700000
set_option maxRecDepth 24706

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
theorem cleanPrice (h : Square X s t f) (hd : debt X s t f ≤ 2) : 4 ≤ countPos X f := by
  have := fourPrice h
  omega

theorem unmarkedPrice (h : Square X s t f) (hd : countPos X (fun a => -f a) ≤ 2) :
    4 ≤ countPos X f :=
  cleanPrice h (Nat.le_trans (onlyNegative X s t f) hd)

end Ternary.RanunculusPrice
