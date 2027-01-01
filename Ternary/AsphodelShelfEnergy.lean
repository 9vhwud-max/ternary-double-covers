import Ternary.AsphodelShelfFees

/-! The retained second moment for arbitrary scale parameters. -/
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
/-- Energy of whole selected lines, with arbitrary positive scale and no tail loss. -/
theorem energy_bound (h : Double L) {s : Nat} (hs : 0<s) (gap : 12*q*R≤s^2) :
    q*s*energyR L R ≤ entryCeiling d R q s (mass L) (haze L) := by
  have a := Nat.mul_le_mul_left 9 (price_estimate h R q)
  have b := Nat.mul_le_mul_left (2*s*(q+R)) (scratch_bound h)
  apply Nat.le_trans (selected_energy h hs gap)
  unfold entryCeiling
  rw [Nat.mul_assoc 9 q]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) a) b

end Ternary.AsphodelShelf
