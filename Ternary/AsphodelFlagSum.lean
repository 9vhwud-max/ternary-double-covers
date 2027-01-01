import Ternary.AsphodelFlagRows

/-! Combine the three scaled payments. -/
namespace Ternary.AsphodelFlag
open Cycle Lift
set_option maxHeartbeats 16020000
set_option maxRecDepth 16026

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
open AsphodelReceipt
open AsphodelCap
open AsphodelGate
open AsphodelChoose
open AsphodelTickets
theorem combine (a : d*s*M≤48*U)
    (b : 8*(9*faultsCeiling d R q M H)≤489*(q*s*U))
    (c : 8*(2*s*(q+R)*(7*d*M+16*d^2*H))≤759*(q*s*U)) :
    entryCeiling d R q s M H ≤ q*s*(444*U) := by
  have e := Nat.mul_le_mul_left (q*s) a
  unfold entryCeiling
  grind

end Ternary.AsphodelFlag
