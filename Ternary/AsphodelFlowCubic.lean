import Ternary.AsphodelFlowLost

/-! Count the entire selected cube of the degree. -/
namespace Ternary.AsphodelFlow
open Cycle Lift
set_option maxHeartbeats 16230000
set_option maxRecDepth 16236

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
theorem cubic_local (h : Double L) (R : Nat) (v : Window d) :
    (loadR L R v)^3 ≤ 2*triples (capture L R v) + 6*R*sourcePairs L v := by
  have a := selected_triples L R v
  have b := three_errors h R v
  have c := Nat.mul_le_mul_right (sourcePairs L v) (capR L R v)
  grind

end Ternary.AsphodelFlow
