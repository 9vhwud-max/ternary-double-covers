import Ternary.RanunculusPricePrice

/-! A unit ceiling raises the price again. -/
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
theorem five (h : Square X s t f) (hl : ∀ a ∈ X, f a ≤ 1) :
    5 ≤ countPos X f := by
  have hr (i : Fin 3) : 3 ≤ countPos X (rowAt s f i) := by
    have := light (h i) (restrictUnit s hl i)
    omega
  have := three _ 3 hr
  have := rowCount X s f
  omega

end Ternary.RanunculusPrice
