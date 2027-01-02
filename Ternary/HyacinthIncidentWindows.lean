import Ternary.HyacinthIncidentEvent

/-! An edge can be charged without selecting either endpoint globally. -/
namespace Ternary.HyacinthIncident
open Cycle Lift
set_option maxHeartbeats 18400000
set_option maxRecDepth 18406

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
theorem windows (s : Simple g) (z : Scale q A.length) :
    q*volume (Event g A)≤sample g A (credit q A.length) := by
  unfold volume sample
  rw [←census_mul]
  exact census_mono 1 1 (price s z)

end Ternary.HyacinthIncident
