import Ternary.TurnstoneTangent

/-! An actual-edge threshold with only a shared-pair surcharge. -/
namespace Ternary.Turnstone
open Lower Chart
set_option maxHeartbeats 3880000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem tangent_sum (h : Double L) :
    4*duos L entropy ≤ 4*(2^d*L.length)+2*(2^d*CometInd.edges L) := by
  have t : 4*duos L entropy ≤ 4*duos L ends+2*(2^d*duos L adj) := by
    clear h
    induction L with
    | nil => simp [duos]
    | cons b A ih =>
      have u := total_le A _ _ (fun c _ => rate b c)
      rw [total_plus,total_scale,total_scale,total_scale,total_scale] at u
      rw [duos,duos,duos,Nat.mul_add (2^d)]
      omega
  rw [endsTotal h] at t
  exact t

theorem charges (h : Double L) :
    12*4^d≤2^d*(8*L.length+CometInd.edges L)+2*duos L penalty := by
  have s := tangent_sum h
  have u := weighted h
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 8]
  omega

theorem pay (h : Double L)
    (u : 2^d*CometInd.edges L+2*duos L penalty≤4*(2^d*L.length)) :
    2^d≤L.length := by
  have a := charges h
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 8] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Turnstone
