import Ternary.TurnstoneSplit

/-! Cancel the shared-pair term paid by coincident two-point traces. -/
namespace Ternary.Turnstone
open Lower Chart
set_option maxHeartbeats 3880000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem raw_sum (L : List (Box d)) :
    total L (fun b => Lower.weight 1 1 d (pairs b)) =
      2^d*(3*L.length+total L pairs) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [total_cons,total_cons,ih,weight_uniform (pairs_le b),List.length_cons]
    grind

theorem coupon (h : Double L) :
    6*4^d + 4*duos L N2 ≤ 2^d*(3*L.length+total L pairs) := by
  have t := census_matched h 1 1
  rw [allPairs,raw_sum] at t
  exact t

theorem weighted (h : Double L) :
    6*4^d ≤ 3*(2^d*L.length)+duos L entropy+duos L penalty := by
  have e := identity_sum L
  rw [accounting (Sandgrouse.partial_of_full h)] at e
  have t := coupon h
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 3] at t
  omega

end Ternary.Turnstone
