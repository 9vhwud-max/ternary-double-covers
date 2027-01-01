import Ternary.AsphodelCostBound

/-! Trade the cubic size for a first moment. -/
namespace Ternary.AsphodelCost
open Cycle Lift
set_option maxHeartbeats 15830000
set_option maxRecDepth 15836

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
theorem one_column (L : List (Box d)) (R q s : Nat) (t : Ink) (z : Window d)
    (b : Box d) (i : Fin d) :
    108*s^2*height L R q t z b i ≤
      108*s^3 + 16*triples (survivor L R q t z b i) + 81*s*faults L R q z i :=
  Screamer.tangent (cubic L R q t z b i) s

end Ternary.AsphodelCost
