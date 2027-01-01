import Ternary.AsphodelPathsCount

/-! Test a row with a specified owner. -/
namespace Ternary.AsphodelHome
open Cycle Lift
set_option maxHeartbeats 15820000
set_option maxRecDepth 15826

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
noncomputable def marked (L : List (Box d)) (R q : Nat) (t : Ink)
    (z : Window d) (b : Box d) (i k : Fin d) :=
  test (SameOwner L R q t z b i k)

theorem if_present (p : SameOwner L R q t z b i k) :
    marked L R q t z b i k=1 := yes p

theorem if_absent (p : ¬SameOwner L R q t z b i k) :
    marked L R q t z b i k=0 := no p

end Ternary.AsphodelHome
