import Ternary.AsphodelPendingMass

/-! A trace square against the exact marking mass. -/
namespace Ternary.AsphodelPending
open Cycle Lift
set_option maxHeartbeats 16320000
set_option maxRecDepth 16326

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
theorem pair_square (h : Double L) (R : Nat) (t : Ink) :
    2*(traceSum L R t)^2 ≤ d^2*mass L*(4*account L R t) := by
  have a := (dwells d).support (widthAt L R t) (fun p => countAt L p.2.2)
    2 (width_support h R t)
  change 2*(traceSum L R t)^2 ≤ doubleSum (d:=d) (fun p => countAt L p.2.2) *
    doubleSum (fun p => (widthAt L R t p)^2) at a
  rw [mark_sum] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (square_sum h R t))

end Ternary.AsphodelPending
