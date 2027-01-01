import Ternary.AsphodelGradeTall

/-! A preselection receipt has both its sibling receipts. -/
namespace Ternary.AsphodelGrade
open Cycle Lift
set_option maxHeartbeats 16040000
set_option maxRecDepth 16046

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
theorem trip (p : tick L v k=1) (a : Ink) : tick L (child v k a) k=1 := by
  have e : axis v k≠none := by intro he; simp [tick,he] at p
  have c : axis (child v k a) k≠none := by rw [child_axis];simp
  simp only [tick,ite_eq_right e] at p
  rw [tick,ite_eq_right c,child,put_twice,p]

end Ternary.AsphodelGrade
