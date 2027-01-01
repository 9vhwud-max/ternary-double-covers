import Ternary.AsphodelGuardRow

/-! The second moment is bounded by incidences. -/
namespace Ternary.AsphodelGuard
open Cycle Lift
set_option maxHeartbeats 16810000
set_option maxRecDepth 16816

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
open AsphodelDial
theorem second (g : Upright L) :
    Brant.tally (fun v => (active L v)^2) ≤ Brant.tally (active L) + 2*Brant.tally (population L) := by
  have w := sumI_mono (tally_row g)
  rw [sumI_add,sumI_mul] at w
  have a (v : Window d) : (active L v)^2=sumI (fun k => live L v k * active L v) := by
    rw [axis_mul,Nat.pow_two];rfl
  rw [funext a,tally_axes]
  unfold population active
  rw [tally_axes (fun v k => live L v k),tally_axes (fun v k => width L v k)]
  exact w

end Ternary.AsphodelGuard
