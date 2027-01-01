import Ternary.AsphodelReverseSplit

/-! Add all uncoloured entries. -/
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
noncomputable def incoming (L : List (Box d)) (R q : Nat) (t : Ink) (z : Window d) :=
  sumI (fun i => sumI (arrival L R q t z i))

theorem split_all (h : Double L) (p : Seats L z b e) (R q : Nat) (t : Ink) :
    incoming L R q t z ≤ colourSum L R q t z b + colourSum L R q t z e := by
  have a := sumI_mono (fun i => sumI_mono (split_mark h p R q t i))
  simp only [sumI_add] at a
  exact a

end Ternary.AsphodelFork
