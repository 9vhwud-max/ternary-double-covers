import Ternary.RanunculusConvertSum

/-! Exact signed sums on a ternary square. -/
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
def Square (X : List α) (s t : α → Side) (f : α → Int) :=
  ∀ i, FullLine X t (rowAt s f i)

theorem grid (h : Square X s t f) (i j : Fin 3) :
    zsum X (fun a => f a * ((s a).hit i * (t a).hit j : Nat)) = 2 := by
  have := h i j
  simpa only [readAt,rowAt,Int.natCast_mul,Int.mul_assoc] using this

end Ternary.RanunculusData
