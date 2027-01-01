import Ternary.AsphodelLinkCore

/-! The first column third carries the exposed line. -/
namespace Ternary.AsphodelCrossing
open Cycle Lift
set_option maxHeartbeats 16700000
set_option maxRecDepth 16706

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
open AsphodelLedge AsphodelSquare AsphodelSplit
open AsphodelKey
open AsphodelMate
open AsphodelLink
theorem first_strip (g : Upright L) (r : Corner L z i k D t)
    (sj : Rise L z j k) (ij : i≠j) (ha : axis z i≠some a) :
    Strip L z i j k a D := by
  refine ⟨back g r,?_,?_⟩
  · intro l p kl
    exact ⟨cross_pair g r p kl,fun h => cross_tip g r p kl h rfl⟩
  intro u y hu hy
  exact third_reach g (r.incidence.step _ hu) (sj.step _ hu) ij
    (restore g r hu) (by rw [child,axis_put_other _ k i _ r.incidence.ne.symm];exact ha) hy

end Ternary.AsphodelCrossing
