import Ternary.RanunculusTollSwitch

/-! Account locally for the positive terms. -/
namespace Ternary.RanunculusAggregate
open Cycle Lift
set_option maxHeartbeats 24770000
set_option maxRecDepth 24776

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
def bids (L : List (Item d)) (r : Point d) (q : Panel d) :=
  countPos L (amount q r)

theorem bidsEq (L : List (Item d)) (r : Point d) (q : Panel d) :
    bids L r q = rent L q r + extra L r q := by
  unfold bids countPos rent RanunculusToll.extra
  simp only [anchoredCount,total_plus]

end Ternary.RanunculusAggregate
