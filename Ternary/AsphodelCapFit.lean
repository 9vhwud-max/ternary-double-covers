import Ternary.AsphodelReceiptRanges

/-! The scales permit absorption of the cubic estimate. -/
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
theorem fits (g : Room d t M H) (r : Nat) :
    12*tol d t r*radius r t≤(slope d t r)^2 := by
  obtain ⟨⟨_,a⟩,b,_⟩ := ranges g r
  have h := Nat.mul_le_mul_right (r^4*t) a
  have e := Nat.pow_le_pow_left b 2
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^2 from Nat.pow_pos (dim g))
  unfold radius
  have u := Nat.zero_le (r^6*t^4)
  grind

end Ternary.AsphodelCap
