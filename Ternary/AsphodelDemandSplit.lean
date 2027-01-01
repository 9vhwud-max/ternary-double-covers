import Ternary.AsphodelDemandPaths

/-! Split the exact account into its four components. -/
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
theorem all_parts (L : List (Box d)) (R : Nat) (t : Ink) :
    account L R t =
      grossFour (fun i j k l z => toll L R z i j k l) +
      grossFour (pairPart L R t) + grossFour (columnPart L R t) +
      grossFour (fun i j k l => columnPart L R t j i k l) := by
  unfold account doubleSum pairBill grossFour
  simp only [debitAt,tally_axes,tally_add,quads,triples,sumI_add]
  rfl

end Ternary.AsphodelDemand
