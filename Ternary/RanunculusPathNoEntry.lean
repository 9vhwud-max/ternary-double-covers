import Ternary.RanunculusPathPath

/-! Clear the incoming fee without ruling out negative coefficients. -/
namespace Ternary.RanunculusPath
open Cycle Lift
set_option maxHeartbeats 24820000
set_option maxRecDepth 24826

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
def Quiet (L : List (Item d)) (r : Point d) (q : Panel d) :=
  ∀ a ∈ L, 0 < amount q r a → jumps q r a.1 ≤ 1

theorem noExtra (hs : Quiet L r q) : extra L r q = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro he
  obtain ⟨a,ha,ht⟩ := pickPositive he
  obtain ⟨hw,_,hn⟩ := outside ht
  have := hs a ha hw
  omega

end Ternary.RanunculusPath
