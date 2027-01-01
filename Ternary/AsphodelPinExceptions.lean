import Ternary.AsphodelPinArrivals

/-! A separate estimate for the exceptional term. -/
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
theorem total_price (h : Double L) (R q : Nat) :
    q*priceAll L R q ≤
      q*(19*d^2*mass L + 16*d^3*haze L) + 512*(R+1)^2*d^2*haze L :=
  exception_bound h R q

end Ternary.AsphodelPin
