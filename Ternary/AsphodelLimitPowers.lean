import Ternary.AsphodelLimitRoom

/-! Comparison of the second and third powers. -/
namespace Ternary.AsphodelLimit
open Cycle Lift
set_option maxHeartbeats 15950000
set_option maxRecDepth 15956

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
theorem enough_two (g : Room d t M H) : d≤t^2 := by
  have a := Nat.mul_le_mul_left d g.small
  have b := enough g
  apply Nat.le_of_mul_le_mul_right _ g.positive
  grind

theorem upper_three (g : Room d t M H) : t^3≤d^2*t := by
  have a := Nat.mul_le_mul_right t (Nat.pow_le_pow_left g.small 2)
  grind

end Ternary.AsphodelLimit
