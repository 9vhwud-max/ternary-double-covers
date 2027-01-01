import Ternary.AsphodelPlacesPair

/-! Its omission avoids the current trit. -/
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
theorem transverse_omit (g : Upright L) (p : On L v i) (q : On L v j)
    (ij : i≠j) (f0 : ThirdAt L v i f) (hy : axis v j=some y) :
    omission (axis f j)≠y := by
  obtain ⟨x,hx⟩ := p.ink
  obtain ⟨t,_,ta,-⟩ := other_two x
  exact AsphodelBoth.skip (f0.away t (by rw [hx]; grind))
    (transverse_pair g p q ij f0) (by rw [child, axis_put_other _ i j _ ij,hy])

end Ternary.AsphodelPlaces
