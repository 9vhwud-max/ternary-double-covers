import Ternary.AsphodelSourceAccount

/-! One trace square for every positive radius. -/
namespace Ternary.AsphodelSource
open Cycle Lift
set_option maxHeartbeats 16380000
set_option maxRecDepth 16386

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
open AsphodelWindow
open AsphodelTrade
open AsphodelCash
open AsphodelDemand
theorem trace_square (h : Double L) (p : 0<R) (t : Ink) :
    2*(traceSum L R t)^2 ≤
      d^2*mass L*(4*(31*R*d^2*mass L+2064*R^2*d^2*haze L)) := by
  apply Nat.le_trans (pair_square h R t)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have a := bill_total h R t
  have e := Nat.mul_le_mul_right (d^2*haze L) (AsphodelTickets.parent_slack p)
  grind

end Ternary.AsphodelSource
