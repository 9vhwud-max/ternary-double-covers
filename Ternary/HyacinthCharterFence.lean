import Ternary.HyacinthSelectiveSelected

/-! A directional estimate for one anchor and an arbitrary preselected graph. -/
namespace Ternary.HyacinthCharter
open Cycle Lift
set_option maxHeartbeats 18440000
set_option maxRecDepth 18446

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
def Fence (v : Bool) (a l t : Nat) (g : Box n → Box n → Bool)
    (A : List (Box n)) (B : Box n) :=
  ∀ C∈A, g B C=true → a≤l*span v B C ∧ span (!v) B C≤t

theorem fence (H : Nat) (f : Fence v a l t g A B) (r : 0<R) (s : singles B≤R^2) :
    2*a*localTest g A (debit H) B≤H*(l*(2*t+R)*2^n) := by
  have i : ∀ C∈A.filter (g B), a≤l*span v B C ∧ span (!v) B C≤t := by
    intro C h
    obtain ⟨u,w⟩ := List.mem_filter.mp h
    exact f C u w
  have u := Nat.mul_le_mul_left 2 (selected H _ (fun C h => (i C h).1))
  have w := Nat.mul_le_mul_left l (GentianCeiling.restricted H r s (fun C h => (i C h).2))
  unfold localTest
  grind

end Ternary.HyacinthCharter
