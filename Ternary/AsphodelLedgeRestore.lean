import Ternary.AsphodelTrapRectangle

/-! The same third serves at the second source. -/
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
theorem restore (g : Upright L) (r : Corner L z i k D t)
    (nu : axis z k≠some u) : ThirdAt L (child z k u) i D := by
  have a := r.incidence.ne.symm
  refine ⟨r.side.pair,?_,?_⟩
  · rw [child,axis_put_other _ k i _ a,r.tip]
  intro x hx
  rw [child,axis_put_other _ k i _ a] at hx
  exact rect g r nu hx

theorem seek (g : Upright L) (p : On L z k) (q : On L z l) (kl : k≠l) :
    ∃ u, axis z k≠some u ∧ On L (child z k u) l := by
  obtain ⟨x,hx⟩ := p.ink
  obtain ⟨t,u,tx,ux,tu⟩ := other_two x
  rcases source_step g p q kl hx tx ux tu with a|a
  · exact ⟨u,by rw [hx];grind,a.2⟩
  exact ⟨t,by rw [hx];grind,a.2⟩

end Ternary.AsphodelLedge
