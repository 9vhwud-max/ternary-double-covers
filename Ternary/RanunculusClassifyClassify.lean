import Ternary.RanunculusPathNoEntry

/-! Eliminate a loss on each short panel. -/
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
def SafePanel (L : List (Item d)) (r : Point d) (q : Panel d) :=
  left q ≤ 2 ∧ Quiet L r q ∧ (left q = 2 → ¬Trouble L r q)

theorem equalRent (h : Covers L) (hs : SafePanel L r q) :
    2^left q + credit L r q = rent L q r := by
  have hl : RanunculusConstant.loss L r q = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro he
    obtain ⟨u,_,w,_⟩ := trouble h hs.1 he
    exact hs.2.2 u w
  rw [book,hl,Nat.add_zero,bidsEq,noExtra hs.2.1,Nat.add_zero]

end Ternary.RanunculusClassify
