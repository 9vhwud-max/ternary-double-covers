import Ternary.RanunculusFreeScalar

/-! Recover an actual panel from a positive total. -/
namespace Ternary.RanunculusLocate
open Cycle Lift
set_option maxHeartbeats 24800000
set_option maxRecDepth 24806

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
open RanunculusFlow
open RanunculusCost
open RanunculusToll
open RanunculusAggregate
open RanunculusConstant
variable {P : List (Panel d)}
open RanunculusFree
theorem pickPositive {g : α → Nat} (h : 0 < total X g) :
    ∃ a ∈ X, 0 < g a := by
  induction X with
  | nil => contradiction
  | cons a X ih =>
    by_cases ha : 0 < g a
    · exact ⟨a,List.mem_cons_self,ha⟩
    rw [total_cons] at h
    obtain ⟨b,hb,he⟩ := ih (by omega)
    exact ⟨b,List.mem_cons_of_mem a hb,he⟩

end Ternary.RanunculusLocate
