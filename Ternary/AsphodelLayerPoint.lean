import Ternary.AsphodelBundleCharge

/-! Cover the original degree at every site. -/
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
noncomputable def chargeLoss (L : List (Box d)) (R : Nat) (v : Window d) :=
  sumI (fun k => lossAt L R k v)

theorem all_slots (L : List (Box d)) (R : Nat) (v : Window d) :
    degree L v ≤ loadR L R v + chargeLoss L R v := by
  have a := sumI_mono (fun k => lost_slot L R k v)
  rw [sumI_add] at a
  exact a

end Ternary.AsphodelLayer
