import Ternary.AsphodelLocalScalar

/-! One comparison of the actual tail masses. -/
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
theorem one_step (h : Double L) (g : Room d t (mass L) (haze L)) (hr : 0<r)
    (e : 5*r*tailMass L ((5*r)^4*t)≤346875*t*mass L) :
    r*tailMass L (r^4*t)≤346875*t*mass L :=
  scalar hr g.positive (compare_tails L _ _) (scale_energy h g (show 0<5*r by omega)) e

end Ternary.AsphodelLocal
