import Ternary.AsphodelInterlockActive

/-! Total activity is at most dimension times bright mass. -/
namespace Ternary.AsphodelInterlock
open Cycle Lift
set_option maxHeartbeats 16830000
set_option maxRecDepth 16836

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
open AsphodelDial
open AsphodelGuard
open AsphodelMatrix
theorem individual (g : Upright L) (z : Window d) :
    2*active L z≤d*countAt L z := by
  have h := sumI_mono (live_bit L z)
  rw [axes_const,Nat.mul_one] at h
  change active L z≤d at h
  by_cases t : active L z=0
  · rw [t,Nat.mul_zero];exact Nat.zero_le _
  exact Nat.le_trans (Nat.mul_le_mul_left 2 h)
    (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (supported g z (by omega)))

theorem active_bound (g : Upright L) :
    2*Brant.tally (active L)≤d*mass L := by
  have t := (sites d).mono (individual g)
  change Brant.tally _ ≤ Brant.tally _ at t
  rwa [tally_mul,tally_mul] at t

end Ternary.AsphodelInterlock
