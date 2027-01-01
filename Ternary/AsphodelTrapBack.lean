import Ternary.AsphodelWarpMates

/-! The column third cannot return along the row. -/
namespace Ternary.AsphodelTrap
open Cycle Lift
set_option maxHeartbeats 16650000
set_option maxRecDepth 16656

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
theorem back (g : Upright L) (r : Corner L z i k D t) :
    axis z k=some (omission (axis D k)) := by
  have s := r.incidence
  obtain ⟨x,hx⟩ := s.row.ink
  obtain ⟨b,e,a0⟩ := take_two g s.row
  obtain ⟨C,cs⟩ := third_at g s.row
  have bm := (in_seats a0).mpr (Or.inl rfl)
  have em := (in_seats a0).mpr (Or.inr rfl)
  obtain ⟨mb,me,be⟩ := full_mates g s cs a0
  have bz : b≠D := fun h => r.misses (h ▸ bm)
  have ez : e≠D := fun h => r.misses (h ▸ em)
  have ac := at_on g (s.step _ r.nx) (cs.away _ r.nx)
  have da := r.side.away _ (avoid (cs.away _ r.nx) ac)
  by_cases ne : omission (axis D k)=x
  · rw [ne,hx]
  have m := carry_letter da (Corner.pair g r) ne
  rw [child,child,child,put_comm _ i k _ _ s.ne,put_twice,← hx,put_back] at m
  exact (three (g.ceiling _) mb me m be bz ez).elim

end Ternary.AsphodelTrap
