import Ternary.RanunculusBaseBase

/-! The panel at the origin earns a strict surplus. -/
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
theorem positive (h : Covers L) (hp : Tiling P) (hk : ∀ q ∈ P, left q ≤ 2)
    (hu : Nightjar.Pure L) (r : Point d) : 1 ≤ total P (credit L r) := by
  obtain ⟨q,hq,he⟩ := RanunculusLocate.find hp
  apply Nat.le_trans _ (member_le hq (credit L r))
  apply reserved h (hk q hq)
  intro a ha
  have hw := hu a ha
  rcases scalarLow he r a.1 with h0|h0 <;> simp [amount,price,hw,h0]

end Ternary.RanunculusBase
