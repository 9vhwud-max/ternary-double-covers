import Ternary.AsphodelPositionExists

/-! Carry a third box across every other active direction. -/
namespace Ternary.AsphodelPlaces
open Cycle Lift
set_option maxHeartbeats 16600000
set_option maxRecDepth 16606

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
theorem no_single (g : Upright L) (p : On L v j) (hv : b∈units L v) :
    isPair (axis b j)=1 := at_on g p hv

theorem transverse_pair (g : Upright L) (p : On L v i) (q : On L v j)
    (ij : i≠j) (f0 : ThirdAt L v i f) : isPair (axis f j)=1 := by
  obtain ⟨x,hx⟩ := p.ink
  obtain ⟨t,u,ta,ua,tu⟩ := other_two x
  have move (a : Ink) (ha : a≠x) (h : oddRow L (child v i a) j) :
      isPair (axis f j)=1 := by
    have aj : axis (child v i a) j≠none := by rw [child, axis_put_other _ i j _ ij]; exact q.letter
    exact no_single g ⟨aj,h⟩ (f0.away _ (by rw [hx]; grind))
  rcases AsphodelBoard.split g p q ij hx ta ua tu with h|h
  · exact move t ta h.1
  exact move u ua h.1

end Ternary.AsphodelPlaces
