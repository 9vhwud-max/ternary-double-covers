import Ternary.AsphodelLineStop

/-! Contract at a fivefold increase of the scale. -/
namespace Ternary.AsphodelLocal
open Cycle Lift
set_option maxHeartbeats 16110000
set_option maxRecDepth 16116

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
theorem scalar (hr : 0<r) (ht : 0<t) {B A : Nat}
    (e : 16*(r^4*t)*A ≤ 25*Y + 60*(r^4*t)*B)
    (a : Y≤444*((5*r)^3*t^2*M))
    (p : 5*r*B ≤ 346875*t*M) :
    r*A ≤ 346875*t*M := by
  have u := Nat.mul_le_mul_left (12*r^3*t) p
  apply Nat.le_of_mul_le_mul_left _ (show 0<16*r^3*t from
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr)) ht)
  grind

end Ternary.AsphodelLocal
