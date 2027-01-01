import Ternary.AsphodelMatrixJoint

/-! A second application of the support inequality. -/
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
theorem supported (g : Upright L) (z : Window d) (p : 0<active L z) :
    2≤countAt L z := by
  by_cases t : ∃ i, live L z i=1
  · obtain ⟨i,u⟩ := t
    exact endpoint_nonzero g.exactTwo u
  have e (i : Fin d) : live L z i=0 := by
    have r := live_bit L z i
    have n : live L z i≠1 := fun h => t ⟨i,h⟩
    omega
  rw [active,funext e,sumI_zero] at p
  omega

theorem active_cauchy (g : Upright L) :
    2*(Brant.tally (active L))^2≤mass L*(Brant.tally (active L)+2*Brant.tally (population L)) := by
  have a := (sites d).support (active L) (countAt L) 2 (supported g)
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (second g))

end Ternary.AsphodelInterlock
