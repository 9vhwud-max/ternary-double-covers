import Ternary.AsphodelCountQuiet

/-! Rows retaining the same owner in the same orientation must pay. -/
namespace Ternary.AsphodelCount
open Cycle Lift
set_option maxHeartbeats 16260000
set_option maxRecDepth 16266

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
structure Shade (L : List (Box d)) (R : Nat) (t : Ink) (z : Window d)
    (i j k : Fin d) (b : Box d) (f : Bool) : Prop where
  link : LinkTwo L R z t i j k
  here : b∈units L z
  there : b∈units L (child z k t)
  way : if f then Forward L (child z k t) z i j k else Forward L (child z k t) z j i k

theorem colour_cost (h : Double L) {f : Bool} (x : Shade L R t z i j k b f)
    (y : Shade L R t z i j l b f) :
    1≤debitAt L R t z i j k l := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro a
  have e := AsphodelLift.both_orders h (at_zero x.link y.link a) x.here x.there y.there
  cases f
  · exact e.2 x.way y.way
  exact e.1 x.way y.way

end Ternary.AsphodelCount
