import Ternary.RanunculusFlowFlow

/-! The simultaneous requirements of a deficient square. -/
namespace Ternary.RanunculusFlow
open Cycle Lift
set_option maxHeartbeats 24740000
set_option maxRecDepth 24746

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
def Trap : {k : Nat} → List α → (α → Box k) → (α → Int) → Prop
  | 2, X, B, f => Strong X (fun a => (B a).1) (fun a => (B a).2.1) f
  | _, _, _, _ => False

theorem trigger {B : α → Box k} (h : Sheet X B f) (hk : k ≤ 2)
    (hp : countPos X f < 2^k) :
    k = 2 ∧ countPos X f = 3 ∧ Trap X B f := by
  match k with
  | 0 => exact False.elim ((Nat.not_lt_of_le (signNeeded (point h))) hp)
  | 1 => exact False.elim ((Nat.not_lt_of_le (lineTwo (line h))) hp)
  | 2 => exact ⟨rfl,cheap (square h) hp⟩
  | _+3 => omega

end Ternary.RanunculusFlow
