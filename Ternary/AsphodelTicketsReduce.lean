import Ternary.AsphodelTicketsParent

/-! Both exceptional costs in eighths of the common scale. -/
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
theorem reduce_cost (hr : 0<R) (a : 24*(19*d^2*M+16*d^3*H)≤35*(s*U))
    (c : 384*R^2*d^2*H ≤ q*s*U) :
    8*(9*faultsCeiling d R q M H) ≤ 489*(q*s*U) := by
  have b := Nat.mul_le_mul_left q a
  have p := Nat.mul_le_mul_right (d^2*H) (parent_slack hr)
  unfold faultsCeiling
  grind

end Ternary.AsphodelTickets
