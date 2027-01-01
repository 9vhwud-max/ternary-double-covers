import Ternary.AsphodelFansLetter

/-! Three letters with a common energy term. -/
namespace Ternary.AsphodelPin
open Cycle Lift
set_option maxHeartbeats 15890000
set_option maxRecDepth 15896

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
noncomputable def arrived (L : List (Box d)) (R q : Nat) := sum3 (paid L R q)

theorem all_letters (h : Double L) (R q s : Nat) :
    108*s^2*arrived L R q ≤
      324*d*s^3*mass L + 576*q*R*energyR L R + 486*s*priceAll L R q := by
  have a := one_letter h R q s 0
  have b := one_letter h R q s 1
  have c := one_letter h R q s 2
  unfold arrived sum3
  grind

end Ternary.AsphodelPin
