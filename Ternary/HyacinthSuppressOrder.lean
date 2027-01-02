import Ternary.HyacinthSuppressConflict

/-! The two orientations reduce to one test in rank order. -/
namespace Ternary.HyacinthSuppress
open Cycle Lift
set_option maxHeartbeats 18480000
set_option maxRecDepth 18486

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
open HyacinthUnion
theorem forward (p : pairs B≤pairs C) :
    link true a l t B C=true ↔ Trigger true a l t B C := by
  rw [linked,GentianClash.up,GentianClash.up,←(reverse B C).2]
  have := orient p
  omega

theorem backward (p : pairs B≤pairs C) :
    link false a l t B C=true ↔ Trigger false a l t C B := by
  rw [linked,GentianClash.down,GentianClash.down,←(reverse B C).2]
  have z := Nat.mul_le_mul_left l (orient p)
  have := orient p
  omega

end Ternary.HyacinthSuppress
