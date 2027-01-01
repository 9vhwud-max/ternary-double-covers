import Ternary.AsphodelIndexGlobal

/-! An explicit relative loss depending on the heavy count. -/
namespace Ternary.AsphodelIndex
open Cycle Lift
set_option maxHeartbeats 16150000
set_option maxRecDepth 16156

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
/-- The new loss envelope for the actual number of boxes. -/
theorem relative (h : Double L) (ht : 0<t) (g : d^3≤t^4)
    (p : d^5*haze L≤t^5*mass L) :
    2^d ≤ 13000*t*L.length := by
  have u := full_cost h ht g p
  rw [show mass L=2^d*L.length from pure_count L,
    show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at u
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d from Nat.pow_pos (by decide))
  grind

end Ternary.AsphodelIndex
