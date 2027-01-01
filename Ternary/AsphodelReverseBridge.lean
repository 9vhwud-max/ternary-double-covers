import Ternary.AsphodelCoupleDouble

/-! Each ray keeps an actual owner. -/
namespace Ternary.AsphodelReverse
open Cycle Lift
set_option maxHeartbeats 15850000
set_option maxRecDepth 15856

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
theorem found (h : Double L) (p : Chosen L R q t z i k) :
    ∃ g, SameOwner L R q t z g i k := by
  obtain ⟨g,a,c⟩ := bridge h p.ray.firm p.ray.ak p.ray.step
  exact ⟨g,p,c,a⟩

end Ternary.AsphodelReverse
