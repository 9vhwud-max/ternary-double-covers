import Ternary.HyacinthPriceCombine

/-! A row-sensitive bound for the union of all witnessed edges. -/
namespace Ternary.HyacinthPrice
open Cycle Lift
set_option maxHeartbeats 18450000
set_option maxRecDepth 18456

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
theorem spend {z : Box n → Nat} (s : Simple g) (p : Budget g A Y z) :
    Y*(A.length+1)*volume (Event g A)≤A.length*total A z ∧
      Y*volume (Event g A)≤total A z :=
  ⟨transform s (fun _ h => collect p h),unweighted s (fun _ h => collect p h)⟩

end Ternary.HyacinthPrice
