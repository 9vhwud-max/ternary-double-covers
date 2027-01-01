import Ternary.AsphodelTriangleSquare

/-! Compare retained energy to the total arrivals. -/
namespace Ternary.AsphodelTriangle
open Cycle Lift
set_option maxHeartbeats 15920000
set_option maxRecDepth 15926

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
open AsphodelColors
theorem from_pairs (h : Double L) (R q : Nat) :
    q*energyR L R ≤ q*arrived L R q + (q+R)*scratches L := by
  have a := census_mono 1 1 (at_origin h R q)
  simp only [census_add,census_mul] at a
  exact Nat.le_trans a (Nat.add_le_add (Nat.mul_le_mul_left q (flow L R q)) (Nat.le_refl _))

end Ternary.AsphodelTriangle
