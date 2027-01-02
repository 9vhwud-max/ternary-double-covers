import Ternary.RanunculusClassifyClassify

/-! A sufficient test with no sign restriction on projected coefficients. -/
namespace Ternary.RanunculusClassify
open Cycle Lift
set_option maxHeartbeats 24830000
set_option maxRecDepth 24836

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
open RanunculusBase
open RanunculusPath
theorem tilingTest (h : Covers L) (hp : Tiling P)
    (hs : ∀ q ∈ P, SafePanel L r q) : 2^d + total P (credit L r) ≤ L.length := by
  have hw := total_le P (fun q => 2^left q + credit L r q) (fun q => rent L q r)
    (fun q hq => Nat.le_of_eq (equalRent h (hs q hq)))
  rw [total_plus,tiles hp,budget hp] at hw
  exact hw

end Ternary.RanunculusClassify
