import Ternary.RanunculusAggregateAggregate

/-! Exchange the positive and occurrence totals. -/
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
theorem sumBids {P : List (Panel d)} (hp : Tiling P) (L : List (Item d)) (r : Point d) :
    total P (bids L r) = L.length + total P (extra L r) := by
  have he : bids L r = fun q => rent L q r + extra L r q :=
    funext (fun q => bidsEq L r q)
  rw [he,total_plus,budget hp]

end Ternary.RanunculusAggregate
