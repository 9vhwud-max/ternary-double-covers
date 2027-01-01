import Ternary.AsphodelPendingCauchy

/-! Put the moving pair outside the opening columns. -/
namespace Ternary.AsphodelPull
open Cycle Lift
set_option maxHeartbeats 16330000
set_option maxRecDepth 16336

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
def grossFour (F : Fin d → Fin d → Fin d → Fin d → Weight d) :=
  quads (fun i j k l => Brant.tally (F i j k l))

theorem first_two (F : Quad d) :
    quads F=sumI (fun k => sumI (fun l => sumI (fun i => sumI (fun j => F i j k l)))) := by
  rw [last_row]
  exact roll (fun k l i => sumI (fun j => F i j k l))

end Ternary.AsphodelPull
