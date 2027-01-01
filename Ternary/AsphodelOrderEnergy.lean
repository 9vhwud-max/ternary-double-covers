import Ternary.AsphodelOrderRate

/-! The selected energy grows at most cubically with the fourth-root radius. -/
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
/-- All scales of the selected energy in a single inequality. -/
theorem scale_energy (h : Double L) (g : Room d t (mass L) (haze L)) (hr : 0<r) :
    energyR L (r^4*t) ≤ 444*(r^3*t^2*mass L) := by
  obtain ⟨p,u⟩ := positive_rates d t hr
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p u)
  exact Nat.le_trans (energy_bound h u (fits g r)) (envelope g hr)

end Ternary.AsphodelOrder
