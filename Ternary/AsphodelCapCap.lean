import Ternary.AsphodelCapFit

/-! Control the tolerance by the selected radius. -/
namespace Ternary.AsphodelCap
open Cycle Lift
set_option maxHeartbeats 15980000
set_option maxRecDepth 15986

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
open AsphodelReceipt
theorem tolerance_cap (g : Room d t M H) (hr : 0<r) :
    tol d t r≤32*radius r t := by
  have a := (ranges g r).1.2
  have b := Nat.mul_le_mul (Nat.pow_le_pow_right hr (by decide : 2≤4)) (upper_three g)
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^2 from Nat.pow_pos (dim g))
  unfold radius
  grind

end Ternary.AsphodelCap
