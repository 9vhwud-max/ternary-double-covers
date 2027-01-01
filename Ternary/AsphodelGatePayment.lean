import Ternary.AsphodelGateBase

/-! Scale the two ordinary costs at once. -/
namespace Ternary.AsphodelGate
open Cycle Lift
set_option maxHeartbeats 15990000
set_option maxRecDepth 15996

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
open AsphodelReceipt
open AsphodelCap
theorem mass_price (g : Room d t M H) (hr : 0<r) :
    24*(19*d^2*M+16*d^3*H)≤35*(slope d t r*goal r t M) := by
  have a := dry_base g
  have b := wet_base g
  have c := Nat.mul_le_mul_right (goal r t M) (ranges g r).2.1
  have e := Nat.mul_le_mul_right (t^4*M) (show 1≤r^6 from Nat.pow_pos hr)
  unfold goal at c ⊢
  apply Nat.le_of_mul_le_mul_left _ (dim g)
  grind

end Ternary.AsphodelGate
