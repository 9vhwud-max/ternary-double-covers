import Ternary.AsphodelBridgePay

/-! Sum the transfers over selected pairs. -/
namespace Ternary.AsphodelColors
open Cycle Lift
set_option maxHeartbeats 15910000
set_option maxRecDepth 15916

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
open AsphodelMarks
open AsphodelPaths
open AsphodelHome
open AsphodelCost
open AsphodelCouple
open AsphodelReverse
open AsphodelFork
open AsphodelShade
open AsphodelFans
open AsphodelPin
open Lightwing (pickup pickup_cost)
open Goosefinch (scratches scratch_bound)
open AsphodelBridge
noncomputable def traffic (L : List (Box d)) (R q : Nat) (v : Window d) :=
  sumI (fun i => sumI (fun k => claim L R q i k v))

theorem flow (L : List (Box d)) (R q : Nat) :
    Brant.tally (traffic L R q) ≤ arrived L R q := by
  have a := sumI_mono (fun i => sumI_mono (claim_total L R q i))
  simp only [sum3,sumI_add] at a
  unfold traffic arrived AsphodelFans.paid incoming
  simp only [sum3,tally_axes]
  exact a

end Ternary.AsphodelColors
