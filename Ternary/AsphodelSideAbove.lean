import Ternary.AsphodelSideEleven

/-! Handle loss parameters larger than the dimension. -/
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
theorem above (h : Double L) (ht : 0<t) (e : d<t) :
    4^d ≤ 13000*t*mass L := by
  have a := split_all h t
  rw [far L e,Nat.mul_zero,Nat.add_zero,Nat.add_mul] at a
  have c := Nat.mul_le_mul_right (mass L) (show 1≤t from ht)
  grind

end Ternary.AsphodelSide
