import Ternary.RanunculusSmallExact

/-! Lower bounds on the three rows. -/
namespace Ternary.RanunculusSpread
open Cycle Lift
set_option maxHeartbeats 24590000
set_option maxRecDepth 24596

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
theorem three (g : Fin 3 → Nat) (c : Nat) (h : ∀ i, c ≤ g i) :
    3 * c ≤ tri g := by
  have := h 0
  have := h 1
  have := h 2
  unfold tri
  omega

end Ternary.RanunculusSpread
