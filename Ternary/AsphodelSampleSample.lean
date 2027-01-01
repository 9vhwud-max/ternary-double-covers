import Ternary.AsphodelRadiusRare

/-! A parameter in terms of the heavy fraction. -/
namespace Ternary.AsphodelSample
open Cycle Lift
set_option maxHeartbeats 16170000
set_option maxRecDepth 16176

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
open AsphodelRadius
theorem convert (h : Double L) (hq : 0<q) (e : q^4≤d) (b : q^5*haze L≤mass L)
    (ht : 0<t) (a : d≤q*t) :
    2^d≤13000*t*L.length :=
  relative h ht (enough_scale hq e a) (enough_rare a b)

end Ternary.AsphodelSample
