import Ternary.AsphodelColorsPair

/-! Count the retained receipts twice at the source. -/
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
theorem at_origin (h : Double L) (R q : Nat) (v : Window d) :
    q*(loadR L R v)^2 ≤
      q*traffic L R q v + (q+R)*sumI (fun i => rowLoss L i v) := by
  have a := sumI_mono (fun i => sumI_mono (selected_pair h R q v i))
  simp only [sumI_add,sumI_mul,axis_mul] at a
  have e := Nat.mul_le_mul_right (sumI (fun i => rowLoss L i v)) (capR L R v)
  unfold traffic loadR rowLoss
  unfold loadR rowLoss at e
  rw [Nat.pow_two,Nat.add_mul,←Nat.add_assoc]
  exact Nat.le_trans a (Nat.add_le_add (Nat.le_refl _) e)

end Ternary.AsphodelTriangle
