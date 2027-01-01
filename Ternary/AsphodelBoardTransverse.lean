import Ternary.AsphodelTritFaces

/-! Parity transport across an active axis. -/
namespace Ternary.AsphodelBoard
open Cycle Lift
set_option maxHeartbeats 16560000
set_option maxRecDepth 16566

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
theorem trit_rule (g : Upright L) (p : On L v i) (ij : i≠j) (hj : axis v j≠none)
    (x0 : axis v i=some x) (a : t≠x) (b : u≠x) (c : t≠u) :
    (oddRow L (child v i t) j ↔ oddRow L (child v i u) j) ↔ ¬oddRow L v j :=
  parity_link g.exactTwo ij x0 a b c (vacant g (On.empty g p)
    (by rw [axis_put_other _ i j _ ij]; exact hj))

end Ternary.AsphodelBoard
