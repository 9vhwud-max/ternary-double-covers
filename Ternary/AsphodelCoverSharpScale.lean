import Ternary.AsphodelSampleTradeoff

/-! The fourth-power scale without rounding. -/
namespace Ternary.AsphodelCover
open Cycle Lift
set_option maxHeartbeats 16180000
set_option maxRecDepth 16186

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
open AsphodelSample
theorem fourth_power (h : Double L) (hq : 0<q) (e : q^4=d)
    (b : q^5*haze L≤mass L) :
    2^d ≤ 13000*q^3*L.length :=
  convert h hq (Nat.le_of_eq e) b (Nat.pow_pos hq) (by grind)

end Ternary.AsphodelCover
