import Ternary.RanunculusBoundBound

/-! The full obstruction at cost three. -/
namespace Ternary.RanunculusBound
open Cycle Lift
set_option maxHeartbeats 24720000
set_option maxRecDepth 24726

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
def Strong (X : List α) (s t : α → Side) (f : α → Int) :=
  3 ≤ debt X s t f ∧ ∀ x ∈ X, 0 < f x →
    2 ≤ f x ∧ small (s x) = 0 ∧ small (t x) = 0

theorem cheap (h : Square X s t f) (hp : countPos X f < 4) :
    countPos X f = 3 ∧ Strong X s t f := by
  have ht := threePos h
  have eq : countPos X f = 3 := by omega
  exact ⟨eq,threeNeg h eq,fun _ hx hz => ⟨heavy h eq hx hz,pairs h eq hx hz⟩⟩

end Ternary.RanunculusBound
