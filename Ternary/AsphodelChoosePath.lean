import Ternary.AsphodelChooseRow

/-! Pay for the two successive selected lines. -/
namespace Ternary.AsphodelChoose
open Cycle Lift
set_option maxHeartbeats 16000000
set_option maxRecDepth 16006

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
open AsphodelReceipt
open AsphodelCap
open AsphodelGate
theorem path_price (g : Room d t M H) (r : Nat) :
    384*(radius r t)^2*d^2*H ≤ tol d t r*slope d t r*goal r t M := by
  have a := Nat.mul_le_mul_right (r^8*t^2) g.rare
  have c := Nat.mul_le_mul_right (goal r t M)
    (Nat.mul_le_mul (ranges g r).1.1 (ranges g r).2.1)
  unfold goal at c ⊢
  unfold radius
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^3 from Nat.pow_pos (dim g))
  grind

end Ternary.AsphodelChoose
