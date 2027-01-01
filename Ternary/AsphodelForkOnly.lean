import Ternary.AsphodelForkSum

/-! Arrivals are supported at multiplicity two. -/
namespace Ternary.AsphodelFork
open Cycle Lift
set_option maxHeartbeats 15860000
set_option maxRecDepth 15866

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
theorem vanish (h : Double L) (a : countAt L z≠2) (R q : Nat) (t : Ink) :
    incoming L R q t z=0 := by
  have r (i k : Fin d) : arrival L R q t z i k=0 :=
    Brant.no (fun g : Chosen L R q t z i k => a (AsphodelOther.end_point h g.ray))
  unfold incoming
  have f (i : Fin d) : arrival L R q t z i=fun _ => 0 := funext (r i)
  simp only [f,sumI_zero]

end Ternary.AsphodelFork
