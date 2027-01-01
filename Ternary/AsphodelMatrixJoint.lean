import Ternary.AsphodelMatrixCauchy

/-! The saved diagonal term survives globally. -/
namespace Ternary.AsphodelMatrix
open Cycle Lift
set_option maxHeartbeats 16820000
set_option maxRecDepth 16826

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
theorem aggregate (g : Upright L) :
    Brant.tally (energy L)+d*Brant.tally (active L)≤d^2*mass L := by
  have e := (sites d).mono (energy_local g)
  change Brant.tally _ ≤ Brant.tally _ at e
  rwa [tally_add,tally_mul,tally_mul] at e

theorem joint (g : Upright L) :
    (Brant.tally (population L))^2+d*(Brant.tally (active L))^2≤d^2*mass L*Brant.tally (active L) := by
  have a := width_cauchy g
  have b := Nat.mul_le_mul_right (Brant.tally (active L)) (aggregate g)
  grind

end Ternary.AsphodelMatrix
