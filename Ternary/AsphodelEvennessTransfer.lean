import Ternary.AsphodelEvennessReorder

/-! Transfer the odd-line bit to the other two trits. -/
namespace Ternary.AsphodelEvenness
open Cycle Lift
set_option maxHeartbeats 16540000
set_option maxRecDepth 16546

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
theorem parity_link (h : Double L) (ij : i≠j)
    (x0 : axis v i=some x) (p : t≠x) (q : u≠x) (r : t≠u)
    (z : ¬oddRow L (put v i none) j) :
    (oddRow L (child v i t) j ↔ oddRow L (child v i u) j) ↔ ¬oddRow L v j := by
  have a := axis_rule L v ij x0 p q r
  have b := mod_split h v j
  have c := (mod_split h (put v i none) j).resolve_right z
  have d1 := mod_split h (child v i t) j
  have d2 := mod_split h (child v i u) j
  unfold oddRow at *
  omega

end Ternary.AsphodelEvenness
