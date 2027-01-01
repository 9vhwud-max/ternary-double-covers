import Ternary.AsphodelRemainderPairStep

/-! Read an arrival backwards from its source. -/
namespace Ternary.AsphodelChoice
open Cycle Lift
set_option maxHeartbeats 16620000
set_option maxRecDepth 16626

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
theorem off_to_rise (g : Upright L) (p : On L v k) (q : On L v i)
    (ki : k≠i) (nx : axis v k≠some t) (a : ¬oddRow L (child v k t) i) :
    Rise L (child v k t) i k := by
  obtain ⟨x,hx⟩ := p.ink
  refine step_of_one g (p.change t) ki ?_ a (child_axis ..) (t:=x) ?_ ?_
  · rw [child,axis_put_other _ k i _ ki]
    exact q.letter
  · exact fun e => nx (by rw [hx,e])
  rw [child,child,put_twice,← hx,put_back]
  exact q.odd

end Ternary.AsphodelChoice
