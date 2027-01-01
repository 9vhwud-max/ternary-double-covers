import Ternary.AsphodelLedgeRestore

/-! A column third has pairs on all other active rows. -/
namespace Ternary.AsphodelLedge
open Cycle Lift
set_option maxHeartbeats 16660000
set_option maxRecDepth 16666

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
open AsphodelTrap
/-- No singleton check on the third coordinate is required. -/
theorem cross_pair (g : Upright L) (r : Corner L z i k D t)
    (q : On L z l) (kl : k≠l) : isPair (axis D l)=1 := by
  obtain ⟨u,nu,qu⟩ := seek g r.incidence.row q kl
  exact transverse_pair g (r.incidence.step _ nu) qu
    (r.incidence.separate q) (restore g r nu)

theorem cross_tip (g : Upright L) (r : Corner L z i k D t)
    (q : On L z l) (kl : k≠l) (hy : axis z l=some y) :
    omission (axis D l)≠y := by
  obtain ⟨u,nu,qu⟩ := seek g r.incidence.row q kl
  exact transverse_omit g (r.incidence.step _ nu) qu (r.incidence.separate q)
    (restore g r nu) (by rw [child,axis_put_other _ k l _ kl,hy])

end Ternary.AsphodelLedge
