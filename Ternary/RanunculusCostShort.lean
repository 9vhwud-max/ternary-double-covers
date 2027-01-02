import Ternary.RanunculusCostCost

/-! A shortage cannot exceed one. -/
namespace Ternary.RanunculusCost
open Cycle Lift
set_option maxHeartbeats 24750000
set_option maxRecDepth 24756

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
theorem short {B : α → Box k} (h : Sheet X B f) (hk : k ≤ 2) :
    2^k - countPos X f ≤ 1 := by
  by_cases e : countPos X f < 2^k
  · obtain ⟨u,v,_⟩ := trigger h hk e
    rw [u,v]
    decide
  omega

end Ternary.RanunculusCost
