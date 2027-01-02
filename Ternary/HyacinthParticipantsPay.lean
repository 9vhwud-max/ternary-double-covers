import Ternary.HyacinthParticipantsMissing

/-! A single nonisolated vertex pays at least its equal share. -/
namespace Ternary.HyacinthParticipants
open Cycle Lift
set_option maxHeartbeats 18370000
set_option maxRecDepth 18376

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
open HyacinthRow
open HyacinthNeighbour
theorem share (s : Simple G) (h : b∈L) (p : 0<deg G L b)
    (z : Scale q m) (l : L.length≤m) :
    q≤(vertices G L).length*credit q m (deg G L b) := by
  have t := Nat.le_trans (bounded G L b) l
  rw [credit,ite_eq_left ⟨p,t⟩]
  exact Nat.le_trans (Nat.le_of_eq (recover z t).symm)
    (Nat.mul_le_mul_right _ (missing s h p))

end Ternary.HyacinthParticipants
