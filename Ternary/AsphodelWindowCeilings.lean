import Ternary.AsphodelPullReverse

/-! Two simultaneous degree bounds. -/
namespace Ternary.AsphodelWindow
open Cycle Lift
set_option maxHeartbeats 16340000
set_option maxRecDepth 16346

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
open AsphodelDock
open AsphodelCount
open AsphodelDepth
open AsphodelError
open AsphodelZones
open AsphodelPoints
open AsphodelTerms
open AsphodelPending
open AsphodelPull
noncomputable def pairPart (L : List (Box d)) (R : Nat) (t : Ink)
    (i j k l : Fin d) (z : Window d) :=
  slot L R (child z k t) i * slot L R (child z k t) j * blemish L k l z

theorem two_caps (L : List (Box d)) (R : Nat) (v : Window d) :
    (loadR L R v)^2 ≤ min (R*d) (R^2) := by
  have a := capR L R v
  have b := Nat.le_trans (AsphodelLow.whole L R v) (degree_cap L v)
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.le_min.mpr ⟨Nat.mul_le_mul a b,Nat.mul_le_mul a a⟩

end Ternary.AsphodelWindow
