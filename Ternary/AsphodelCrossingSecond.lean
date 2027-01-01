import Ternary.AsphodelCrossingFirst

/-! The second column third also reaches this line. -/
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
theorem second_strip (g : Upright L) (si : Rise L z i k)
    (r : Corner L z j k E t) (ij : i≠j) (ea : omission (axis E i)≠a) :
    Strip L z i j k a E := by
  refine ⟨back g r,?_,?_⟩
  · intro l p kl
    exact ⟨cross_pair g r p kl,fun h => cross_tip g r p kl h rfl⟩
  intro u y hu hy
  have R := restore g r hu
  have ny : axis (child z k u) j≠some y := by rw [R.tip];exact fun h => hy (Option.some.inj h)
  exact carry_letter (R.away _ ny)
    (transverse_pair g (r.incidence.step _ hu) (si.step _ hu) ij.symm R) ea

end Ternary.AsphodelCrossing
