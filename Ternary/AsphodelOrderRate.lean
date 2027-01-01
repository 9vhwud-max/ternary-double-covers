import Ternary.AsphodelFlagSum

/-! The numerical envelope at every scale. -/
namespace Ternary.AsphodelOrder
open Cycle Lift
set_option maxHeartbeats 16030000
set_option maxRecDepth 16036

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
open AsphodelReceipt
open AsphodelCap
open AsphodelGate
open AsphodelChoose
open AsphodelTickets
open AsphodelFlag
theorem envelope (g : Room d t M H) (hr : 0<r) :
    entryCeiling d (radius r t) (tol d t r) (slope d t r) M H ≤
      tol d t r * slope d t r * (444*goal r t M) :=
  combine (head g r)
    (reduce_cost (positive_radius hr g.positive) (mass_price g hr) (path_price g r))
    (reduce_fee (tolerance_cap g hr) (row_price g hr) _)

end Ternary.AsphodelOrder
