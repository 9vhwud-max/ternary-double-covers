import Ternary.AsphodelShadeLower

/-! Counting faults in both orders. -/
namespace Ternary.AsphodelFans
open Cycle Lift
set_option maxHeartbeats 15880000
set_option maxRecDepth 15886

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
noncomputable def energyR (L : List (Box d)) (R : Nat) :=
  Brant.tally (fun v => (loadR L R v)^2)

noncomputable def priceAll (L : List (Box d)) (R q : Nat) :=
  triples (total3D (exceptionCost L R q))

theorem from_windows (L : List (Box d)) (R q : Nat) :
    Brant.tally (localCost L R q)=priceAll L R q := by
  unfold localCost faults priceAll triples total3D
  simp only [tally_axes]

end Ternary.AsphodelFans
