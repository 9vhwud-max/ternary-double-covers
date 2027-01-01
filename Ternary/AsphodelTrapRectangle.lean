import Ternary.AsphodelTrapBack

/-! Full support off both central letters. -/
namespace Ternary.AsphodelTrap
open Cycle Lift
set_option maxHeartbeats 16650000
set_option maxRecDepth 16656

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
open AsphodelDirection
open AsphodelPosition
open AsphodelPlaces
open AsphodelRemainderPair
open AsphodelThread AsphodelChoice
variable {B C D E F : Box d}
open AsphodelWarp
theorem rect (g : Upright L) (r : Corner L z i k D t)
    (nu : axis z k≠some u) (na : axis z i≠some a) :
    D∈units L (child (child z k u) i a) := by
  have da := r.side.away a (by
    rw [child,axis_put_other _ k i _ r.incidence.ne.symm]
    exact na)
  have ne : omission (axis D k)≠u := fun e => nu (by rw [back g r,e])
  have m := carry_letter da (Corner.pair g r) ne
  rwa [child,child,child,put_comm _ i k _ _ r.incidence.ne,put_twice] at m

end Ternary.AsphodelTrap
