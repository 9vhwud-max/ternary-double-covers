import Ternary.AsphodelRemainderPairRise

/-! One active alternative suffices. -/
namespace Ternary.AsphodelRemainderPair
open Cycle Lift
set_option maxHeartbeats 16610000
set_option maxRecDepth 16616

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
theorem step_of_one (g : Upright L) (p : On L z k) (ki : k≠i)
    (hi : axis z i≠none) (f : ¬oddRow L z i) (hx : axis z k=some x)
    (tx : t≠x) (a : oddRow L (child z k t) i) :
    Rise L z i k := by
  refine ⟨p,ki.symm,hi,f,?_⟩
  intro u nu
  refine ⟨by rw [child,axis_put_other _ k i _ ki];exact hi,?_⟩
  by_cases e : t=u
  · rwa [← e]
  have ux : u≠x := by intro e; exact nu (by rw [e,hx])
  exact ((trit_rule g p ki hi hx tx ux e).mpr f).mp a

end Ternary.AsphodelRemainderPair
