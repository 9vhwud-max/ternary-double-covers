import Ternary.RanunculusTollToll

/-! At least two switches are needed outside the base. -/
namespace Ternary.RanunculusToll
open Cycle Lift
set_option maxHeartbeats 24760000
set_option maxRecDepth 24766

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
theorem outside (hs : 0 < stray q r a) :
    0 < amount q r a ∧ anchor q r a = 0 ∧ 2 ≤ jumps q r a.1 := by
  unfold stray pos at hs
  split at hs
  · next h =>
    have h0 := dir_sign (q:=q) (r:=r) (a:=a) (Int.ne_of_gt h)
    have ha : anchor q r a = 0 := by omega
    have he : jumps q r a.1 ≠ 0 := fun e => by have := (h0.1 e).1; omega
    have ho : jumps q r a.1 ≠ 1 := fun e => by have := h0.2 e; omega
    exact ⟨h,ha,by omega⟩
  omega

end Ternary.RanunculusToll
