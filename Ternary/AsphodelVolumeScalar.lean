import Ternary.AsphodelVolumeSquare

/-! Trade a high degree against a square and the loss. -/
namespace Ternary.AsphodelVolume
open Cycle Lift
set_option maxHeartbeats 16080000
set_option maxRecDepth 16086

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
theorem bridge_cost (A B C R : Nat) (e : A≤B+C) :
    16*R*(test (R≤A)*A)≤25*B^2+20*R*C := by
  by_cases p : R≤A
  · rw [yes p,Nat.one_mul]
    have a := Nat.mul_le_mul_left R p
    have c := Nat.mul_le_mul_left R e
    have b := cross_term R B
    grind
  rw [no p,Nat.zero_mul,Nat.mul_zero]
  exact Nat.zero_le _

end Ternary.AsphodelVolume
