import Ternary.AsphodelOuterCharge

/-! Count the failures after summing the third slot. -/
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
noncomputable def sourcePairs (L : List (Box d)) (v : Window d) :=
  sumI (fun i => rowLoss L i v)

theorem three_errors (h : Double L) (R : Nat) (v : Window d) :
    triples (joint L R v) ≤ triples (capture L R v) + 3*loadR L R v*sourcePairs L v := by
  have u := triple_mono (each_triple h R v)
  simp only [triples,sumI_add,sumI_mul,axis_mul] at u
  unfold triples loadR sourcePairs rowLoss
  grind

end Ternary.AsphodelFlow
