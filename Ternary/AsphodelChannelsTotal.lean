import Ternary.AsphodelChannelsWidth

/-! A first bound for the total number of arrivals. -/
namespace Ternary.AsphodelChannels
open Cycle Lift
set_option maxHeartbeats 16760000
set_option maxRecDepth 16766

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
theorem width_support (g : Upright L) (z : Window d) (k : Fin d)
    (h : 0<width L z k) : 1≤live L z k := by
  have w := width_row g z k
  by_cases e : live L z k=0
  · rw [e,Nat.mul_zero] at w; omega
  omega

theorem total_bound (g : Upright L) (z : Window d) :
    population L z≤d*active L z := by
  have w := sumI_mono (width_row g z)
  rwa [sumI_mul] at w

end Ternary.AsphodelChannels
