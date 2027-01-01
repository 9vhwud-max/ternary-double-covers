import Ternary.AsphodelLetterExact

/-! Different omissions of two owners. -/
namespace Ternary.AsphodelDirection
open Cycle Lift
set_option maxHeartbeats 16580000
set_option maxRecDepth 16586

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
open AsphodelBoard AsphodelBoth
open AsphodelLetter
theorem at_on (g : Upright L) (p : On L v i) (m : b∈units L v) :
    isPair (axis b i)=1 := live_pair (as_live g p) b m

theorem apart (g : Upright L) (p : On L v i) (s : Seats L v b e) :
    omission (axis b i)≠omission (axis e i) := by
  have le := endpoint_distinct g.exactTwo (On.full g p) i
  rw [as_live g p] at le
  rcases s with a|a <;> rw [a] at le
  · exact incompatible _ _ le
  exact Ne.symm (incompatible _ _ le)

theorem clear_tag (g : Upright L) (p : On L v i) (m : b∈units L v)
    (hx : axis v i=some x) : omission (axis b i)≠x :=
  AsphodelBoth.skip m (at_on g p m) hx

end Ternary.AsphodelDirection
