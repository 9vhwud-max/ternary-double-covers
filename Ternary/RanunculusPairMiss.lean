import Ternary.RanunculusPairPair

/-! Exactly two positive terms in each physical row. -/
namespace Ternary.RanunculusPair
open Cycle Lift
set_option maxHeartbeats 24690000
set_option maxRecDepth 24696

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
theorem fullRow (h : Square X s t f) (hp : countPos X f = 3) (i : Fin 3) :
    countPos X (rowAt s f i) = 2 := by
  have hl (j : Fin 3) := lineTwo (h j)
  have := hl 0
  have := hl 1
  have := hl 2
  have he := rowCount X s f
  simp only [tri] at he
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by exact (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases hi with hi|hi|hi <;> subst i <;> omega

end Ternary.RanunculusPair
