import Ternary.AsphodelCoupleSingle

/-! Combine two colours before forgetting their names. -/
namespace Ternary.AsphodelCouple
open Cycle Lift
set_option maxHeartbeats 15840000
set_option maxRecDepth 15846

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
theorem two_colours (h : Double L) (R q s : Nat) (t : Ink) (z : Window d)
    (b e : Box d) :
    108*s^2*(colourSum L R q t z b + colourSum L R q t z e) ≤
      216*d*s^3 + 192*q*(loadR L R z)^3 + 162*s*localCost L R q z := by
  have p := one_colour h R q s t z b
  have r := one_colour h R q s t z e
  grind

end Ternary.AsphodelCouple
