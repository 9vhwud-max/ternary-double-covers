import Ternary.AsphodelLabelsRotate

/-! Keep a strict saving for each active axis. -/
namespace Ternary.AsphodelLabels
open Cycle Lift
set_option maxHeartbeats 16790000
set_option maxRecDepth 16796

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
theorem energy_local (g : Upright L) (z : Window d) :
    energy L z+d*active L z≤d^2*countAt L z := by
  have t := sumI_mono (cost_column g z)
  rw [sumI_add,sumI_add,rotate,sumI_mul,sumI_mul,axes_const,fan_sum] at t
  have s := total_bound g z
  unfold active at *
  grind

end Ternary.AsphodelLabels
