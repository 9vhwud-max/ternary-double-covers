import Ternary.HyacinthSelectiveFloor

/-! A fixed row of partners pays every capped degree test. -/
namespace Ternary.HyacinthSelective
open Cycle Lift
set_option maxHeartbeats 18430000
set_option maxRecDepth 18436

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
theorem selected (H : Nat) (U : List (Box n)) (p : ∀ C∈U, a≤l*span v B C) :
    a*within B (fun x => debit H (units U x).length)≤
    l*within B (GentianLift.charge H v B U) := by
  rw [←GentianWeights.times,←GentianWeights.times]
  apply GentianWeights.mono
  intro x
  exact floor_cap H (fun C h => p C (List.mem_filter.mp h).1)

end Ternary.HyacinthSelective
