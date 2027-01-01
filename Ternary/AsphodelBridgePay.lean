import Ternary.AsphodelBridgeRead

/-! A received entry is charged at most once. -/
namespace Ternary.AsphodelBridge
open Cycle Lift
set_option maxHeartbeats 15900000
set_option maxRecDepth 15906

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
theorem claim_total (L : List (Box d)) (R q : Nat) (i k : Fin d) :
    Brant.tally (claim L R q i k) ≤
      sum3 (fun a => Brant.tally (fun z => arrival L R q a z i k)) := by
  unfold claim
  simp only [sum3,tally_add]
  exact Nat.add_le_add (Nat.add_le_add (pickup_cost ..) (pickup_cost ..)) (pickup_cost ..)

end Ternary.AsphodelBridge
