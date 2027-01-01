import Ternary.AsphodelArrayCancel

/-! A cubic upper bound on the number of active incidences. -/
namespace Ternary.AsphodelArray
open Cycle Lift
set_option maxHeartbeats 16840000
set_option maxRecDepth 16846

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
open AsphodelInterlock
variable {M X P Q W t : Nat}
/-- No loss in the leading coefficient of the activity estimate. -/
theorem activity_cube (g : Upright L) :
    (Brant.tally (active L))^3≤d^2*(mass L)^3 :=
  remove_population (active_cauchy g) (joint g) (by have w := active_bound g;omega)

end Ternary.AsphodelArray
