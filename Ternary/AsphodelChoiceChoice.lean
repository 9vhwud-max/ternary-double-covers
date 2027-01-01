import Ternary.AsphodelChoiceReturn

/-! Exactly one of the two alternatives is an arrival. -/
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
theorem source_step (g : Upright L) (p : On L v k) (q : On L v i)
    (ki : k≠i) (hx : axis v k=some x)
    (tx : t≠x) (ux : u≠x) (tu : t≠u) :
    (Rise L (child v k t) i k ∧ On L (child v k u) i) ∨
    (Rise L (child v k u) i k ∧ On L (child v k t) i) := by
  have lt (a : Ink) : axis (child v k a) i≠none := by
    rw [child,axis_put_other _ k i _ ki]
    exact q.letter
  rcases AsphodelBoard.split g p q ki hx tx ux tu with e|e
  · exact Or.inr ⟨off_to_rise g p q ki (by rw [hx];grind) e.2,lt _,e.1⟩
  exact Or.inl ⟨off_to_rise g p q ki (by rw [hx];grind) e.2,lt _,e.1⟩

end Ternary.AsphodelChoice
