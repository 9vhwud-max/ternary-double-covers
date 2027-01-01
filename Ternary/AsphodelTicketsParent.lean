import Ternary.AsphodelChoosePath

/-! Absorb the parent surcharge and bound the leading term. -/
namespace Ternary.AsphodelTickets
open Cycle Lift
set_option maxHeartbeats 16010000
set_option maxRecDepth 16016

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
open AsphodelReceipt
open AsphodelCap
open AsphodelGate
open AsphodelChoose
theorem parent_slack (ha : 0<R) :
    (R+1)^2≤4*R^2 := by
  have a := Nat.pow_le_pow_left (show R+1≤2*R by omega) 2
  grind

theorem head (g : Room d t M H) (r : Nat) :
    d*slope d t r*M≤48*goal r t M := by
  have a := Nat.mul_le_mul_right M (ranges g r).2.2
  unfold goal
  grind

end Ternary.AsphodelTickets
