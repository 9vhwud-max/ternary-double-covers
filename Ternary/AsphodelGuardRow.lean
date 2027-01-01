import Ternary.AsphodelDialDiagonal

/-! Sum the transport over columns. -/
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
theorem tally_pair (g : Upright L) (k i : Fin d) :
    Brant.tally (fun v => live L v k * live L v i) ≤
      (if i=k then 1 else 0)*Brant.tally (fun v => live L v k) + 2*Brant.tally (arrival L i k) := by
  have w := (sites d).mono (fun v => each_pair g v k i)
  change Brant.tally _ ≤ Brant.tally _ at w
  rw [tally_add,tally_mul] at w
  exact Nat.le_trans w (Nat.add_le_add_left (alt_cost _ _) _)

theorem tally_row (g : Upright L) (k : Fin d) :
    Brant.tally (fun v => live L v k * active L v) ≤
      Brant.tally (fun v => live L v k) + 2*Brant.tally (fun v => width L v k) := by
  have t := sumI_mono (tally_pair g k)
  rw [sumI_add,axis_mul,sumI_delta,Nat.one_mul] at t
  simp only [active,width,←sumI_mul,tally_axes]
  exact t

end Ternary.AsphodelGuard
