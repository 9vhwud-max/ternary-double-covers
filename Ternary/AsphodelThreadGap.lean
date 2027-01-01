import Ternary.AsphodelThreadJump

/-! The two original owners have the same gap. -/
namespace Ternary.AsphodelThread
open Cycle Lift
set_option maxHeartbeats 16630000
set_option maxRecDepth 16636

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
theorem common_gap (g : Upright L) (s : Rise L z i k)
    (mb : b∈units L z) (me : e∈units L z) (c0 : ThirdAt L z k f) :
    omission (axis e i)=omission (axis b i) := by
  obtain ⟨x,hx⟩ := s.ink
  obtain ⟨pb,pf,bf⟩ := pair_both g s mb c0
  obtain ⟨pe,_,ef⟩ := pair_both g s me c0
  obtain ⟨t,nt,_⟩ := jump g s.row mb
  have fx : omission (axis f i)≠x :=
    AsphodelBoth.skip (c0.away _ nt) pf (by rw [child,axis_put_other _ k i _ s.ne.symm,hx])
  exact three_ink fx bf.symm (AsphodelBoth.skip mb pb hx).symm ef
    (AsphodelBoth.skip me pe hx)

end Ternary.AsphodelThread
