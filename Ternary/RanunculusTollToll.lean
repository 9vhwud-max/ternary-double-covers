import Ternary.RanunculusCostShort

/-! Count extra positives by their actual occurrences. -/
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
def stray (q : Panel d) (r : Point d) (a : Item d) :=
  pos (amount q r a) - anchor q r a

def extra (L : List (Item d)) (r : Point d) (q : Panel d) :=
  total L (stray q r)

theorem anchoredCount (q : Panel d) (r : Point d) (a : Item d) :
    pos (amount q r a) = anchor q r a + stray q r a := by
  have hb : anchor q r a = 0 ∨ anchor q r a = 1 := binary q _
  rcases hb with h|h
  · simp [stray,h]
  have := anchored h
  simp [stray,h,pos,this]

end Ternary.RanunculusToll
