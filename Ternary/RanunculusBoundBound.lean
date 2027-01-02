import Ternary.RanunculusForcedCover

/-! Every positive in a cheap square has weight at least two. -/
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
theorem heavy (h : Square X s t f) (hp : countPos X f = 3)
    {x : α} (hx : x ∈ X) (hz : 0 < f x) : 2 ≤ f x := by
  have hh (b : Side) : ∃ i, b.hit i = 1 := by
    cases b <;> rename_i u <;> revert u <;> decide
  obtain ⟨i,hi⟩ := hh (s x)
  have hu := heavyLine (h i) (fullRow h hp i) hx
  simp only [rowAt,readAt,hi,Int.natCast_one,Int.mul_one] at hu
  omega

end Ternary.RanunculusBound
