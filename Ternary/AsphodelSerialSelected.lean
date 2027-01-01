import Ternary.AsphodelSerialAbsorb

/-! A bound before replacing exceptional costs. -/
namespace Ternary.AsphodelSerial
open Cycle Lift
set_option maxHeartbeats 15930000
set_option maxRecDepth 15936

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
theorem selected_energy (h : Double L) {s : Nat} (hs : 0<s) (gap : 12*q*R≤s^2) :
    q*s*energyR L R ≤
      6*q*d*s^2*mass L + 9*q*priceAll L R q + 2*s*(q+R)*scratches L :=
  absorb hs gap (from_pairs h R q) (all_letters h R q s)

end Ternary.AsphodelSerial
