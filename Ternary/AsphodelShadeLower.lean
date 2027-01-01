import Ternary.AsphodelShadePoint

/-! Use the retained ceiling only once. -/
namespace Ternary.AsphodelShade
open Cycle Lift
set_option maxHeartbeats 15870000
set_option maxRecDepth 15876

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
theorem cubic_to_square (L : List (Box d)) (R : Nat) (v : Window d) :
    (loadR L R v)^3 ≤ R*(loadR L R v)^2 := by
  rw [show (3:Nat)=2+1 from rfl,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (capR L R v)

end Ternary.AsphodelShade
