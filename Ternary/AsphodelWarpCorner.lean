import Ternary.AsphodelThreadGap

/-! A column third at one specified source. -/
namespace Ternary.AsphodelWarp
open Cycle Lift
set_option maxHeartbeats 16640000
set_option maxRecDepth 16646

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
/-- A column third may be chosen at a single off-row letter. -/
structure Corner (L : List (Box d)) (z : Window d) (i k : Fin d)
    (D : Box d) (t : Ink) : Prop where
  incidence : Rise L z i k
  nx : axis z k≠some t
  side : ThirdAt L (child z k t) i D

theorem Corner.pair (g : Upright L) (r : Corner L z i k D t) :
    isPair (axis D k)=1 :=
  transverse_pair g (r.incidence.step _ r.nx) (r.incidence.row.change t)
    r.incidence.ne r.side

theorem Corner.tip (r : Corner L z i k D t) : axis z i=some (omission (axis D i)) := by
  have h := r.side.tip
  rwa [child,axis_put_other _ k i _ r.incidence.ne.symm] at h

end Ternary.AsphodelWarp
