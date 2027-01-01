import Ternary.AsphodelForksEmpty

/-! Charge two columns while saving the inactive part. -/
namespace Ternary.AsphodelForks
open Cycle Lift
set_option maxHeartbeats 16780000
set_option maxRecDepth 16786

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
theorem cost_pair (g : Upright L) (z : Window d) (i j : Fin d) :
    meetRows L z i j + 2*live L z i ≤
      countAt L z + (if j=i then 1 else 0)*fans L z i := by
  have t := meet_bound L z i j
  have u := live_bit L z i
  by_cases p : live L z i=1
  · have a := On.full g (from_live g p)
    rw [active_empty g p] at t
    omega
  by_cases q : countAt L z<2
  · rw [idle_empty g q] at t; omega
  split
  · omega
  next h => have w := off_diagonal g z (Ne.symm h); omega

theorem cost_column (g : Upright L) (z : Window d) (i : Fin d) :
    sumI (meetRows L z i) + d*(2*live L z i) ≤ d*countAt L z + fans L z i := by
  have t := sumI_mono (cost_pair g z i)
  rwa [sumI_add,sumI_add,axes_const,axes_const,axis_mul,sumI_delta,Nat.one_mul] at t

end Ternary.AsphodelForks
