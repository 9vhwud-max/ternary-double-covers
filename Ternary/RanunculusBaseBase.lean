import Ternary.RanunculusLocateZero

/-! A local positive reserve under a unit ceiling. -/
namespace Ternary.RanunculusBase
open Cycle Lift
set_option maxHeartbeats 24810000
set_option maxRecDepth 24816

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
open RanunculusLocate
theorem reserved (h : Covers L) (hk : left q ≤ 2)
    (hl : ∀ a ∈ L, amount q r a ≤ 1) : 1 ≤ credit L r q := by
  have hw : Sheet L (fun a => retain q a.1) (amount q r) := projected h q r
  have ht := strictSheet hw hk hl
  unfold credit bids
  omega

end Ternary.RanunculusBase
