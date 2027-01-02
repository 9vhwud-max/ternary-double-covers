import Ternary.HyacinthIncidentWindows

/-! Capped degree totals imply a uniform union bound for an arbitrary graph. -/
namespace Ternary.HyacinthReceipt
open Cycle Lift
set_option maxHeartbeats 18410000
set_option maxRecDepth 18416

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
theorem transform (s : Simple g)
    (c : ∀ i, i≤A.length → Y*sample g A (debit i)≤i*Z) :
    Y*(A.length+1)*volume (Event g A)≤A.length*Z := by
  obtain ⟨q,p⟩ := common A.length
  exact HyacinthIntegral.convert (additive g A) p c (windows s p)

end Ternary.HyacinthReceipt
