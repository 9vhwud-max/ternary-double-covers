import Ternary.AsphodelLayerPoint

/-! The total loss is bounded by three times a degree tail. -/
namespace Ternary.AsphodelLayer
open Cycle Lift
set_option maxHeartbeats 16070000
set_option maxRecDepth 16076

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
open AsphodelEntry
open AsphodelBundle
theorem all_loss (L : List (Box d)) (R : Nat) :
    Brant.tally (chargeLoss L R)≤3*tailMass L R := by
  have a := sumI_mono (line_loss L R)
  rw [sumI_mul,token_total] at a
  unfold chargeLoss
  rw [tally_axes]
  exact a

end Ternary.AsphodelLayer
