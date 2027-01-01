import Ternary.AsphodelTotalExpand

/-! The letter cost of a single triple. -/
namespace Ternary.AsphodelTotal
open Cycle Lift
set_option maxHeartbeats 16240000
set_option maxRecDepth 16246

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
theorem capture_axis (L : List (Box d)) (R : Nat) (i j k : Fin d) :
    Brant.tally (fun v => capture L R v i j k) ≤
      sum3 (fun t => Brant.tally (entry L R t i j k)) := by
  unfold capture
  simp only [sum3,tally_add]
  exact Nat.add_le_add (Nat.add_le_add (pickup_cost ..) (pickup_cost ..)) (pickup_cost ..)

end Ternary.AsphodelTotal
