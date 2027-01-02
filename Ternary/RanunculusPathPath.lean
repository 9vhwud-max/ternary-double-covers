import Ternary.RanunculusBasePure

/-! Deficient panels have two retained axes. -/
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
def Trouble (L : List (Item d)) (r : Point d) (q : Panel d) :=
  Trap L (fun a => retain q a.1) (amount q r)

theorem trouble (h : Covers L) (hk : left q ≤ 2)
    (he : 0 < RanunculusConstant.loss L r q) :
    left q = 2 ∧ bids L r q = 3 ∧ Trouble L r q ∧ RanunculusConstant.loss L r q = 1 := by
  have hw : Sheet L (fun a => retain q a.1) (amount q r) := projected h q r
  have hm : bids L r q < 2^left q := by unfold RanunculusConstant.loss at he; omega
  obtain ⟨a,b,c⟩ := trigger hw hk hm
  have hb : bids L r q = 3 := b
  refine ⟨a,hb,c,?_⟩
  rw [RanunculusConstant.loss,a,hb]

end Ternary.RanunculusPath
