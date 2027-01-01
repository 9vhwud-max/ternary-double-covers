import Ternary.AsphodelReachTails

/-! The degree tail is zero past the dimension. -/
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
theorem far (L : List (Box d)) (p : d<R) : tailMass L R=0 := by
  have a (v : Window d) : tall L R v=0 := by
    have g := degree_cap L v
    rw [tall,Brant.no (show ¬ R≤degree L v by omega),Nat.zero_mul]
  rw [tailMass,funext a]
  simp [Brant.tally,census_const]

end Ternary.AsphodelLine
