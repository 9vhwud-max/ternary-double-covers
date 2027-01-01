import Ternary.AsphodelLineFar

/-! Large radii start the descent. -/
namespace Ternary.AsphodelLine
open Cycle Lift
set_option maxHeartbeats 16100000
set_option maxRecDepth 16106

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
theorem past (L : List (Box d)) (hr : d<r) (ht : 0<t) :
    tailMass L (r^4*t)=0 := by
  have u := Nat.pow_le_pow_right (show 0<r by omega) (by decide : 1≤4)
  rw [Nat.pow_one] at u
  have e := Nat.mul_le_mul_left (r^4) (show 1≤t from ht)
  apply far L
  omega

end Ternary.AsphodelLine
