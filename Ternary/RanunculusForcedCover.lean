import Ternary.RanunculusForcedForced

/-! A positive residual at each trit still costs two. -/
namespace Ternary.RanunculusForced
open Cycle Lift
set_option maxHeartbeats 24710000
set_option maxRecDepth 24716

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
theorem residual (h : ∀ i, 0 < zsum X (rowAt s f i)) : 2 ≤ countPos X f := by
  have ht := three (fun i => countPos X (rowAt s f i)) 1 (fun i => anyNecessary (h i))
  have := rowCount X s f
  omega

theorem heavyLine (h : FullLine X s f) (hp : countPos X f = 2)
    {x : α} (hx : x ∈ X) : f x ≠ 1 := by
  intro he
  obtain ⟨Y,hy,hc⟩ := RanunculusForced.remove hx
  have hw (i : Fin 3) : 0 < zsum Y (rowAt s f i) := by
    have ht : zsum X (rowAt s f i) = 2 := h i
    rw [hy] at ht
    have hu : rowAt s f i x ≤ 1 := by
      have hh (b : Side) (v : Fin 3) : b.hit v ≤ 1 := by
        cases b <;> rename_i u <;> revert u v <;> decide
      have := hh (s x) i
      simp only [rowAt,readAt,he,Int.one_mul]
      omega
    omega
  have := residual hw
  rw [hc,he,show pos 1 = 1 by decide] at hp
  omega

end Ternary.RanunculusForced
