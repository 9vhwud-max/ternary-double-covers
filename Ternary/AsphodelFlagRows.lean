import Ternary.AsphodelTicketsReduce

/-! The row term in the same units. -/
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
theorem reduce_fee (a : q≤32*R) (b : 16*R*(7*d*M+16*d^2*H)≤23*(q*U)) (s : Nat) :
    8*(2*s*(q+R)*(7*d*M+16*d^2*H)) ≤ 759*(q*s*U) := by
  have e := Nat.mul_le_mul_right (s*(7*d*M+16*d^2*H)) a
  have f := Nat.mul_le_mul_left s b
  grind

end Ternary.AsphodelFlag
