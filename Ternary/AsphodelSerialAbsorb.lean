import Ternary.AsphodelTriangleDemand

/-! A numerical absorption of the cubic error. -/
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
theorem absorb {A Y X F M s : Nat} (hs : 0<s) (gap : 12*q*R≤s^2)
    (lower : q*Y ≤ q*A + (q+R)*F)
    (upper : 108*s^2*A ≤ 324*d*s^3*M + 576*q*R*Y + 486*s*X) :
    q*s*Y ≤ 6*q*d*s^2*M + 9*q*X + 2*s*(q+R)*F := by
  have u := Nat.mul_le_mul_left q upper
  have l := Nat.mul_le_mul_left (108*s^2) lower
  have b := Nat.mul_le_mul_right (q*Y) gap
  have a := Nat.zero_le (q*s^2*Y)
  apply Nat.le_of_mul_le_mul_left _ (show 0<54*s by omega)
  grind

end Ternary.AsphodelSerial
