import Ternary.RanunculusConstantConstant

/-! A lossless balance on the whole tiling. -/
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
theorem balance {P : List (Panel d)} (hp : Tiling P) (L : List (Item d)) (r : Point d) :
    2^d + total P (credit L r) =
      L.length + total P (extra L r) + total P (loss L r) := by
  have he : (fun q => 2^left q + credit L r q) =
      (fun q => bids L r q + loss L r q) := funext (book L r)
  have := congrArg (total P) he
  rw [total_plus,total_plus,tiles hp,sumBids hp] at this
  exact this

end Ternary.RanunculusConstant
