import Ternary.AsphodelIndexRelative

/-! Clearing the fourth power condition. -/
namespace Ternary.AsphodelRadius
open Cycle Lift
set_option maxHeartbeats 16160000
set_option maxRecDepth 16166

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
open AsphodelEntry
open AsphodelBundle
open AsphodelLayer
open AsphodelVolume
open AsphodelReach
open AsphodelLine
open AsphodelLocal
open AsphodelPrice
open AsphodelBudget
open AsphodelSide
open AsphodelIndex
theorem enough_scale (hq : 0<q) (e : q^4≤d) (a : d≤q*t) :
    d^3≤t^4 := by
  have p := Nat.mul_le_mul_right (d^3) e
  have b := Nat.pow_le_pow_left a 4
  apply Nat.le_of_mul_le_mul_left _ (show 0<q^4 from Nat.pow_pos hq)
  grind

end Ternary.AsphodelRadius
