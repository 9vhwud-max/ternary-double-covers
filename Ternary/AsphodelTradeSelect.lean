import Ternary.AsphodelWindowPair

/-! Charge the smaller ceiling against the pair test. -/
namespace Ternary.AsphodelTrade
open Cycle Lift
set_option maxHeartbeats 16350000
set_option maxRecDepth 16356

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
theorem cap_pairs (L : List (Box d)) (R : Nat) (t : Ink) :
    grossFour (pairPart L R t) ≤ min (R*d) (R^2)*scratches L := by
  have a := sumI_mono (fun k => sumI_mono (fun l => census_mono 1 1 (bill_at L R t k l)))
  change (sumI (fun k => sumI (fun l => Brant.tally (fun z =>
    sumI (fun i => sumI (fun j => pairPart L R t i j k l z)))))) ≤
    sumI (fun k => sumI (fun l => Brant.tally (fun z =>
      min (R*d) (R^2)*blemish L k l z))) at a
  simp only [tally_axes,tally_mul,sumI_mul] at a
  rw [grossFour,first_two]
  simp only [scratches,rowLoss,tally_axes]
  exact a

end Ternary.AsphodelTrade
