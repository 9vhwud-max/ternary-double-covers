import Ternary.HyacinthParticipantsPay

/-! Sum the shares over a sublist while keeping the original degrees. -/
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
theorem portion (s : Simple G) (z : Scale q m) (l : L.length≤m)
    (i : ∀ b∈U, b∈L) :
    (U.filter (active G L)).length*q ≤
    (vertices G L).length*total U (fun b => credit q m (deg G L b)) := by
  induction U with
  | nil => simp
  | cons b U ih =>
    rw [List.filter_cons,total_cons,Nat.mul_add]
    have r := ih (fun u h => i u (by simp [h]))
    split
    next h =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (share s (i b (by simp)) (of_decide_eq_true h) z l) r
    next => omega

end Ternary.HyacinthPopulation
