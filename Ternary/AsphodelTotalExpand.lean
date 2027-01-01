import Ternary.AsphodelFlowCubic

/-! Pair counts before and after summing over moving axes. -/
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
noncomputable def widthAt (L : List (Box d)) (R : Nat) (t : Ink) (p : PairSite d) :=
  sumI (fun k => entry L R t p.1 p.2.1 k p.2.2)

noncomputable def traceSum (L : List (Box d)) (R : Nat) (t : Ink) :=
  doubleSum (widthAt L R t)

theorem expand (L : List (Box d)) (R : Nat) (t : Ink) :
    traceSum L R t=triples (fun i j k => Brant.tally (entry L R t i j k)) := by
  simp only [traceSum,widthAt,doubleSum,triples,tally_axes]

end Ternary.AsphodelTotal
