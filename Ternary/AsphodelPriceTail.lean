import Ternary.AsphodelPriceInduction

/-! The retained estimate controls every degree tail. -/
namespace Ternary.AsphodelPrice
open Cycle Lift
set_option maxHeartbeats 16120000
set_option maxRecDepth 16126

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
theorem tail_bound (h : Double L) (g : Room d t (mass L) (haze L)) (hr : 0<r) :
    r*tailMass L (r^4*t) ≤ 346875*t*mass L := by
  apply backwards d (fun r => r*tailMass L (r^4*t) ≤ 346875*t*mass L) _ _ r hr
  · intro j hj
    rw [past L hj g.positive,Nat.mul_zero]
    exact Nat.zero_le _
  intro j hj p
  exact one_step h g hj p

end Ternary.AsphodelPrice
