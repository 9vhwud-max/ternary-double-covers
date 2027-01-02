import Ternary.RanunculusAggregateTiling

/-! The two signed differences. -/
namespace Ternary.RanunculusConstant
open Cycle Lift
set_option maxHeartbeats 24780000
set_option maxRecDepth 24786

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
def credit (L : List (Item d)) (r : Point d) (q : Panel d) :=
  bids L r q - 2^left q

def loss (L : List (Item d)) (r : Point d) (q : Panel d) :=
  2^left q - bids L r q

theorem book (L : List (Item d)) (r : Point d) (q : Panel d) :
    2^left q + credit L r q = bids L r q + loss L r q := by
  unfold credit loss
  omega

end Ternary.RanunculusConstant
