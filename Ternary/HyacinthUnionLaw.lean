import Ternary.HyacinthUnionDouble

/-! Double-ended triggers give a symmetric loopless graph. -/
namespace Ternary.HyacinthUnion
open Cycle Lift
set_option maxHeartbeats 18470000
set_option maxRecDepth 18476

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
open HyacinthReceipt
open HyacinthSampling
open GentianChannels (span)
open GentianZone (within)
open GentianVariance (singles)
open HyacinthSelective
open HyacinthCharter
open HyacinthPrice
open HyacinthSieve
open GentianMarks (Trigger)
open FuchsiaSpread
open FuchsiaBasis (K)
variable {h : Nat}
theorem law (v : Bool) (a l t : Nat) (n : Nat) : Simple (α:=Box n) (link v a l t) := by
  constructor
  · intro B
    simp [link,test,GentianBalance.reflexive]
  · intro B C h
    exact linked.mpr (linked.mp h).symm

theorem fenced (v : Bool) (a l t : Nat) (A : List (Box n)) (B : Box n) :
    Fence v a l t (link v a l t) A B :=
  fun _ _ h => (linked.mp h).1.2

end Ternary.HyacinthUnion
