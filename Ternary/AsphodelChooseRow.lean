import Ternary.AsphodelGatePayment

/-! The total row bill under the rescaling. -/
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
theorem row_price (g : Room d t M H) (hr : 0<r) :
    16*radius r t*(7*d*M+16*d^2*H) ≤ 23*(tol d t r*goal r t M) := by
  have a := Nat.mul_le_mul_left (r^4*t) (dry_base g)
  have b := Nat.mul_le_mul_left (r^4*t) (wet_base g)
  have c := Nat.mul_le_mul_right (goal r t M) (ranges g r).1.1
  have e := Nat.mul_le_mul_right (t^5*M) (Nat.pow_le_pow_right hr (by decide : 4≤5))
  unfold goal at c ⊢
  unfold radius
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^2 from Nat.pow_pos (dim g))
  grind

end Ternary.AsphodelChoose
