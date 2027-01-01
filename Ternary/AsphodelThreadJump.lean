import Ternary.AsphodelChoiceChoice

/-! Every actual owner survives in another position. -/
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
theorem jump (g : Upright L) (p : On L z k) (mb : b∈units L z) :
    ∃ t, axis z k≠some t ∧ b∈units L (child z k t) := by
  obtain ⟨x,hx⟩ := p.ink
  obtain ⟨a,t,ax,tx,at0⟩ := other_two x
  have h := at_on g p mb
  by_cases e : omission (axis b k)=a
  · exact ⟨t,by rw [hx];grind,carry_letter mb h (by rw [e];exact at0)⟩
  exact ⟨a,by rw [hx];grind,carry_letter mb h e⟩

theorem pair_both (g : Upright L) (s : Rise L z i k)
    (mb : b∈units L z) (c0 : ThirdAt L z k f) :
    isPair (axis b i)=1 ∧ isPair (axis f i)=1 ∧
      omission (axis b i)≠omission (axis f i) := by
  obtain ⟨t,nt,bt⟩ := jump g s.row mb
  have ft := c0.away t nt
  have p := s.step t nt
  have ne : b≠f := fun e => c0.misses (e ▸ mb)
  exact ⟨at_on g p bt,at_on g p ft,tag_neq g p bt ft ne⟩

end Ternary.AsphodelThread
