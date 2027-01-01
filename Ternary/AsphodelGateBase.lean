import Ternary.AsphodelCapCap

/-! Put heavy and ordinary mass in common units. -/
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
theorem dry_base (g : Room d t M H) : d^3*M ≤ t^4*M := Nat.mul_le_mul_right _ g.floor

theorem wet_base (g : Room d t M H) : d^4*H ≤ t^4*M := by
  have a := g.rare
  have b := Nat.mul_le_mul_right (t^4*M) g.small
  apply Nat.le_of_mul_le_mul_left _ (dim g)
  grind

end Ternary.AsphodelGate
