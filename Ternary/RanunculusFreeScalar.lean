import Ternary.RanunculusFreeFree

/-! A zero panel has only physical fixed factors. -/
namespace Ternary.RanunculusFree
open Cycle Lift
set_option maxHeartbeats 24790000
set_option maxRecDepth 24796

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
theorem scalarLow (h : ones q = 0) (r : Point d) (b : Box d) :
    scalar q r b = 0 ∨ scalar q r b = 1 := by
  induction q with
  | endp => exact Or.inr rfl
  | keep q ih => exact ih h r.2 b.2
  | fix t q ih =>
    cases t
    · have e (v : Fin 3) (w : Side) : cell v w false = 0 ∨ cell v w false = 1 := by
        cases w <;> rename_i u <;> revert u v <;> decide
      rcases ih h r.2 b.2 with f|f <;> rcases e r.1 b.1 with g|g <;> simp [scalar,f,g]
    · simp [ones] at h

end Ternary.RanunculusFree
