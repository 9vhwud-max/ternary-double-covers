import Ternary.HyacinthSieveConstant

/-! The finite multiplier persists for every symmetric choice of edges. -/
namespace Ternary.HyacinthSieve
open Cycle Lift
set_option maxHeartbeats 18460000
set_option maxRecDepth 18466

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
theorem arbitrary (s : Simple g) (f : ∀ B∈A, Fence v a l t g A B)
    (r : 0<R) (d : n≤R^2) :
    2*a*(A.length+1)*volume (Event g A)≤A.length*(l*(2*t+R)*(A.length*2^n)) ∧
    2*a*volume (Event g A)≤l*(2*t+R)*(A.length*2^n) := by
  have h := spend s (flat f r d)
  rw [constant,show A.length*(l*(2*t+R)*2^n)=l*(2*t+R)*(A.length*2^n) by grind] at h
  exact h

end Ternary.HyacinthSieve
