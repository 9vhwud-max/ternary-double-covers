import Ternary.AsphodelBundleLost

/-! One child can be charged for at most three slots. -/
namespace Ternary.AsphodelBundle
open Cycle Lift
set_option maxHeartbeats 16060000
set_option maxRecDepth 16066

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
open AsphodelEntry
theorem line_loss (L : List (Box d)) (R : Nat) (k : Fin d) :
    Brant.tally (lossAt L R k) ≤ 3*Brant.tally (token L R k) := by
  have a := pickup_cost k 0 (token L R k)
  have b := pickup_cost k 1 (token L R k)
  have c := pickup_cost k 2 (token L R k)
  unfold lossAt
  simp only [sum3,tally_add]
  omega

end Ternary.AsphodelBundle
