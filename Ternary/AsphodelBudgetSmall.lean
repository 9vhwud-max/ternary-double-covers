import Ternary.AsphodelPriceTail

/-! A point is low or contributes to the degree tail. -/
namespace Ternary.AsphodelBudget
open Cycle Lift
set_option maxHeartbeats 16130000
set_option maxRecDepth 16136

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
theorem small_or_tall (h : Double L) (R : Nat) (v : Window d) :
    2*degree L v ≤ R*countAt L v+2*tall L R v := by
  by_cases a : R≤degree L v
  · rw [tall,yes a,Nat.one_mul]
    exact Nat.le_add_left ..
  by_cases b : 0<degree L v
  · have c := Nat.mul_le_mul_left R (supported h v b)
    omega
  omega

end Ternary.AsphodelBudget
