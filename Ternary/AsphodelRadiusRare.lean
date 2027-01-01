import Ternary.AsphodelRadiusPower

/-! Clearing the fifth power condition. -/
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
theorem enough_rare (a : d≤q*t) (b : q^5*H≤M) : d^5*H≤t^5*M := by
  have p := Nat.mul_le_mul_right H (Nat.pow_le_pow_left a 5)
  have e := Nat.mul_le_mul_left (t^5) b
  grind

end Ternary.AsphodelRadius
