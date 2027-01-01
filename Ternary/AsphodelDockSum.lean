import Ternary.AsphodelTotalAxis

/-! Sum the simultaneous captures. -/
namespace Ternary.AsphodelDock
open Cycle Lift
set_option maxHeartbeats 16250000
set_option maxRecDepth 16256

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
open AsphodelTrace3
open AsphodelPair
open AsphodelAxis
open Lightwing (pickup pickup_cost)
open AsphodelOuter
open Goosefinch (scratches scratch_bound)
open AsphodelFlow
open AsphodelTotal
theorem capture_sum (L : List (Box d)) (R : Nat) :
    Brant.tally (fun v => triples (capture L R v)) ≤ sum3 (traceSum L R) := by
  have a := triple_mono (capture_axis L R)
  simp only [sum3,triple_add] at a
  simp only [sum3,expand,triples,tally_axes]
  exact a

end Ternary.AsphodelDock
