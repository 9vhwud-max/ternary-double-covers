import Ternary.RanunculusClassifyAggregate

/-! Strictness for an ordinary list. -/
namespace Ternary.RanunculusFinale
open Cycle Lift
set_option maxHeartbeats 24840000
set_option maxRecDepth 24846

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
open RanunculusClassify
theorem strict {A : List (Box d)} (h : Double A) (hp : Tiling P)
    (hs : ∀ q ∈ P, SafePanel (tag A []) r q) : 2^d < A.length := by
  have hw := tilingTest (Nightjar.as_tag h) hp hs
  rw [tag_len,List.length_nil,Nat.add_zero] at hw
  have := positive (Nightjar.as_tag h) hp (fun q hq => (hs q hq).1) (Nightjar.clean_tag A) r
  omega

end Ternary.RanunculusFinale
