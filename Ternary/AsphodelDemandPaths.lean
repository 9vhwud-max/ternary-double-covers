import Ternary.AsphodelCashBoth

/-! Use the integrated two-path total. -/
namespace Ternary.AsphodelDemand
open Cycle Lift
set_option maxHeartbeats 16370000
set_option maxRecDepth 16376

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
theorem two_paths (L : List (Box d)) (R : Nat) :
    grossFour (fun i j k l z => toll L R z i j k l) ≤ 512*(R+1)^2*d^2*haze L := by
  rw [grossFour,last_row]
  have e (i k l : Fin d) :
      sumI (fun j => Brant.tally (fun z => toll L R z i j k l))=total3D (strain L R) i k l := by
    unfold total3D strain
    rw [tally_axes]
  have eq : (fun i k l => sumI (fun j => Brant.tally (fun z => toll L R z i j k l))) =
      total3D (strain L R) := funext (fun i => funext (fun k => funext (e i k)))
  rw [eq]
  exact strain_total L R

end Ternary.AsphodelDemand
