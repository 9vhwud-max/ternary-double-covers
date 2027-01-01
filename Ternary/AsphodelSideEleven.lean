import Ternary.AsphodelBudgetAll

/-! An explicit initial scale for recovering the whole mass. -/
namespace Ternary.AsphodelSide
open Cycle Lift
set_option maxHeartbeats 16140000
set_option maxRecDepth 16146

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
theorem start_at_eleven (h : Double L) (g : Room d t (mass L) (haze L)) :
    4^d≤13000*t*mass L := by
  have a := split_all h (11^4*t)
  have b := tail_bound h g (show 0<11 by decide)
  have c := Nat.mul_le_mul_right (mass L) (show 1≤t from g.positive)
  rw [Nat.add_mul] at a
  grind

end Ternary.AsphodelSide
