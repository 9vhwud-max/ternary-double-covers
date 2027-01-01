import Ternary.AsphodelVolumeScalar

/-! A pointwise comparison of two arbitrary thresholds. -/
namespace Ternary.AsphodelReach
open Cycle Lift
set_option maxHeartbeats 16090000
set_option maxRecDepth 16096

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
theorem site_loss (L : List (Box d)) (R S : Nat) (v : Window d) :
    16*R*tall L R v ≤ 25*(loadR L S v)^2 + 20*R*chargeLoss L S v :=
  bridge_cost _ _ _ _ (all_slots L S v)

end Ternary.AsphodelReach
