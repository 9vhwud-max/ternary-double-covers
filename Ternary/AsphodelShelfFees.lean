import Ternary.AsphodelSerialSelected

/-! The explicit two-path envelope. -/
namespace Ternary.AsphodelShelf
open Cycle Lift
set_option maxHeartbeats 15940000
set_option maxRecDepth 15946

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
open AsphodelTriangle
open AsphodelSerial
def faultsCeiling (d R q M H : Nat) :=
  q*(19*d^2*M + 16*d^3*H) + 512*(R+1)^2*d^2*H

def entryCeiling (d R q s M H : Nat) :=
  6*q*d*s^2*M + 9*faultsCeiling d R q M H + 2*s*(q+R)*(7*d*M+16*d^2*H)

theorem price_estimate (h : Double L) (R q : Nat) :
    q*priceAll L R q ≤ faultsCeiling d R q (mass L) (haze L) :=
  total_price h R q

end Ternary.AsphodelShelf
