import Ternary.RanunculusLocateLocate

/-! A tiling has a panel with no fixed ones. -/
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
theorem find (hp : Tiling P) : ∃ q ∈ P, ones q = 0 := by
  have ht : 0 < total P (fun q => inside q (originBits d)) := by rw [hp]; decide
  obtain ⟨q,hq,e⟩ := pickPositive ht
  have hb := binary q (originBits d)
  exact ⟨q,hq,RanunculusFree.origin q (by omega)⟩

end Ternary.RanunculusLocate
