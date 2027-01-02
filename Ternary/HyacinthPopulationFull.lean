import Ternary.HyacinthPopulationPortion

/-! A window containing any edge buys a full unit of reciprocal credit. -/
namespace Ternary.HyacinthPopulation
open Cycle Lift
set_option maxHeartbeats 18380000
set_option maxRecDepth 18386

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
open HyacinthRow
open HyacinthNeighbour
open HyacinthParticipants
theorem full (s : Simple G) (z : Scale q m) (l : L.length≤m)
    (h : b∈L) (k : c∈L) (g : G b c=true) :
    q≤total L (fun b => credit q m (deg G L b)) := by
  have p := List.length_pos_of_mem (both_active s h k g).1
  exact Nat.le_of_mul_le_mul_left (portion s z l (fun _ i => i : ∀ b∈L, b∈L)) p

end Ternary.HyacinthPopulation
